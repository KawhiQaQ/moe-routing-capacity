module
public import MoeStraggler.SampledGate

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable def empiricalLoss {B : ℕ → ℕ} (θ : ℝ) (y : BatchSample B) :=
  ∑ i, max 0 (observed y i-(y.1.1:ℝ)^(θ-1))

private theorem double_gap {u v : ℝ} (h : u<v) :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)^u < (n:ℝ)^v := by
  have H := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 2
  filter_upwards [H,eventually_gt_atTop 0] with n h' hn
  have HH := mul_lt_mul_of_pos_right h' (Real.rpow_pos_of_pos (by positivity : 0<(n:ℝ)) u)
  change _ < (n:ℝ)^(v-u)*(n:ℝ)^u at HH
  rwa [←Real.rpow_add (by positivity),sub_add_cancel] at HH

private theorem compare_loss {ι : Type*} [Fintype ι] (p q : ι → ℝ) {h c C : ℝ}
    (hh : 0≤h) (hc : 2*h≤c) (hC : 2*c≤C)
    (env : ∀ i, q i ≤ 2*max h (p i) ∧ (h≤p i → p i/2≤q i)) :
    (∑ i, max 0 (p i-C))/2 ≤ (∑ i, max 0 (q i-c)) ∧
    (∑ i, max 0 (q i-c)) ≤ 2*∑ i, max 0 (p i-h) := by
  constructor
  · rw [sum_div]; apply sum_le_sum; intro i _
    by_cases H : p i≤C
    · simp [max_eq_left (sub_nonpos.mpr H)]
    · have hp := (env i).2 (by linarith [lt_of_not_ge H])
      rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge H))]
      linarith [le_max_right 0 (q i-c)]
  · rw [mul_sum]; apply sum_le_sum; intro i _
    apply max_le (by positivity)
    by_cases H : p i≤h
    · have hq := (env i).1; rw [max_eq_left H] at hq
      linarith [le_max_left 0 (p i-h)]
    · have hq := (env i).1; rw [max_eq_right (le_of_not_ge H)] at hq
      linarith [le_max_right 0 (p i-h)]

private theorem rare_pos {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1) {θ : ℝ}
    (hθ : (a:ℝ)<θ) (ht : θ<2*Real.sqrt a/(1+Real.sqrt a)) :
    ∀ᶠ x in typical a, 0<lostMass b θ x := by
  have h1 : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hh : Real.sqrt (1-θ)<Real.sqrt (b:ℝ) :=
    (Real.sqrt_lt_sqrt_iff_of_pos (show 0<(b:ℝ) from hb)).mpr (by linarith)
  have hneg : -(Real.sqrt b-Real.sqrt (1-θ))^2/(a:ℝ)<0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hh))) ha
  filter_upwards [(gaussian_rare_loss_exponent ha hb hab hθ ht).eventually (gt_mem_nhds hneg)] with x h
  have non : 0≤lostMass b θ x := sum_nonneg fun i _ => le_max_left _ _
  exact lt_of_le_of_ne non (fun H => by rw [←H,Real.log_zero,zero_div] at h; exact h.false)

theorem log_sandwich {α : Type*} {F : Filter α} {N A V Z : α → ℝ}
    {l u : ℝ} (hN : Tendsto N F atTop) (hA : ∀ᶠ x in F, 0<A x)
    (L : Tendsto (fun x => Real.log (A x)/Real.log (N x)) F (𝓝 l))
    (U : Tendsto (fun x => Real.log (Z x)/Real.log (N x)) F (𝓝 u))
    (bounds : ∀ᶠ x in F, A x/2≤V x ∧ V x≤2*Z x) :
    (∀ r<l, ∀ᶠ x in F, r < Real.log (V x)/Real.log (N x)) ∧
    (∀ r>u, ∀ᶠ x in F, Real.log (V x)/Real.log (N x)<r) := by
  have small : Tendsto (fun x => Real.log 2 / Real.log (N x)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hN)
  constructor
  · intro r hr
    filter_upwards [(L.sub small).eventually (lt_mem_nhds (by simpa using hr : r<l-0)),
      hA,bounds,hN.eventually_gt_atTop 1] with x hx hpos h hxN
    apply hx.trans_le
    rw [←sub_div,←Real.log_div hpos.ne' (by norm_num : (2:ℝ)≠0)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (half_pos hpos) h.1) (Real.log_pos hxN).le
  · intro r hr
    filter_upwards [(small.add U).eventually (gt_mem_nhds (by simpa using hr : 0+u<r)),
      hA,bounds,hN.eventually_gt_atTop 1] with x hx hpos h hxN
    apply lt_of_le_of_lt _ hx
    have hv := (half_pos hpos).trans_le h.1
    have hz : 0<Z x := by linarith [h.2]
    change _ ≤ _ + _
    rw [←add_div,←Real.log_mul (by norm_num : (2:ℝ)≠0) hz.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log hv h.2) (Real.log_pos hxN).le

set_option maxHeartbeats 900000 in
/-- Rare overflow exponent for a sampled finite token batch, with simultaneous
    growth of expert count and batch size. The premise B≥E eventually suffices. -/
theorem empirical_rare_loss_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) {θ : ℝ}
    (hθ : (a:ℝ)<θ) (ht : θ<2*Real.sqrt a/(1+Real.sqrt a)) :
    Tendsto (fun y : BatchSample B => Real.log (empiricalLoss θ y)/Real.log y.1.1) (sampled a hb B)
      (𝓝 (-(Real.sqrt b-Real.sqrt (1-θ))^2/(a:ℝ))) := by
  let f := fun t : ℝ => -(Real.sqrt b-Real.sqrt (1-t))^2/(a:ℝ)
  let z := 2*Real.sqrt a/(1+Real.sqrt a)
  let F := sampled a hb B
  have proj := sampled_environment a hb B
  have size := (typical_size a).comp proj
  have cts : Continuous f := by dsimp [f]; fun_prop
  have compare {v w : ℝ} (hv : (a:ℝ)<v) (hvt : v<θ) (htw : θ<w) (hw : w<z) :
      (∀ r<f w, ∀ᶠ y : BatchSample B in F, r<Real.log (empiricalLoss θ y)/Real.log y.1.1) ∧
      (∀ r>f v, ∀ᶠ y : BatchSample B in F, Real.log (empiricalLoss θ y)/Real.log y.1.1<r) := by
    apply log_sandwich (l:=f w) (u:=f v) (F:=F) (N:=fun y => (y.1.1:ℝ)) (A:=fun y => lostMass b w y.1)
      (Z:=fun y => lostMass b v y.1) (V:=empiricalLoss θ)
    · exact (tendsto_natCast_atTop_atTop (R:=ℝ)).comp size
    · have H := proj.eventually (p:=fun x => 0<lostMass b w x) (rare_pos (θ:=w) ha hb hab (hθ.trans htw) hw)
      exact H
    · have H := (gaussian_rare_loss_exponent (θ:=w) ha hb hab (hθ.trans htw) hw).comp proj
      exact H
    · have H := (gaussian_rare_loss_exponent (θ:=v) ha hb hab hv (hvt.trans ht)).comp proj
      exact H
    · filter_upwards [observed_envelope a hb B hB (lt_trans (show 0<(a:ℝ) from ha) hv),
          size.eventually (double_gap (by linarith : v-1<θ-1)),
          size.eventually (double_gap (by linarith : θ-1<w-1))] with y e h1 h2
      exact compare_loss (conditionalWinner b y.1.2) (observed y) (Real.rpow_nonneg (Nat.cast_nonneg y.1.1) (v-1)) h1.le h2.le e
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have near := (cts.continuousAt (x:=θ)).tendsto.eventually (lt_mem_nhds (show r<f θ from hr))
    obtain ⟨w,⟨H,hw⟩,htw⟩ := ((eventually_nhdsWithin_of_eventually_nhds (near.and (gt_mem_nhds ht))).and
      (self_mem_nhdsWithin (s:=Ioi θ))).exists
    exact (compare (v:=((a:ℝ)+θ)/2) (by linarith) (by linarith) htw hw).1 r H
  · intro r hr
    have near := (cts.continuousAt (x:=θ)).tendsto.eventually (gt_mem_nhds (show f θ<r from hr))
    obtain ⟨v,⟨H,hv⟩,hvt⟩ := ((eventually_nhdsWithin_of_eventually_nhds (near.and (lt_mem_nhds hθ))).and
      (self_mem_nhdsWithin (s:=Iio θ))).exists
    exact (compare (w:=(θ+z)/2) hv hvt (by change θ<(θ+z)/2; linarith [show θ<z from ht])
      (by linarith [show θ<z from ht])).2 r H

end MoeStraggler
