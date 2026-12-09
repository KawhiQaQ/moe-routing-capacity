module
public import MoeStraggler.REMTransition

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology Set

/-- s is the reciprocal choice count, viewed as a continuous variational parameter. -/
noncomputable def remRootRate (τ s : ℝ) :=
  if s≤1-τ then 1-s+τ^2/(1-s)-remFree τ else 2*τ-remFree τ

private theorem root_positive (τ s : ℝ) (x : Environment) (hn : 0<x.1) :
    0<hallRoot (1/s) (remGate τ x) := by
  have : Nonempty (Fin x.1) := Fin.pos_iff_nonempty.mp hn
  have pos : 0<remPartition τ x.2 := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have full : mass (remGate τ x) univ = 1 := by
    unfold mass remGate; rw [←sum_div]; exact div_self pos.ne'
  have h := le_sup' (fun v : Finset (Fin x.1) => mass (remGate τ x) v/(v.card:ℝ)^(1/(1/s))) (mem_univ (univ : Finset (Fin x.1)))
  apply lt_of_lt_of_le _ h; rw [full,card_univ,Fintype.card_fin]; positivity

private theorem rem_root_limit {τ s : ℝ} (ht : 0≤τ) (hs : 0 < s) (hs1 : s<1) :
    Tendsto (fun x : Environment => Real.log (hallRoot (1/s) (remGate τ x))/Real.log x.1)
      (typical 1) (𝓝 (remRootRate τ s)) := by
  let d := 1/s
  have hd : 1<d := (one_lt_div hs).mpr hs1
  have inv : 1/d=s := by dsimp [d]; simp
  let f := if τ≤1-1/d then d*τ^2/(d-1) else if τ≤1 then 1-d*(1-τ)^2 else 1
  have h := ((rem_hall_transition (d:=d) hd ht).sub_const 1).const_mul s
  have eqn : remRootRate τ s=s*(f-1) := by
    dsimp only [remRootRate,f]; rw [inv]
    by_cases H : s≤1-τ
    · have A : τ≤1-s := by linarith
      have B : τ≤1 := by linarith
      simp only [H,A,B,remFree,ite_true,d]; field_simp [hs.ne',sub_ne_zero.mpr hs1.ne']; ring
    · have A : ¬τ≤1-s := by linarith
      simp only [H,A,remFree,ite_false,d]; split_ifs <;> field_simp <;> ring
  rw [eqn]; apply h.congr'
  filter_upwards [(typical_size 1).eventually_gt_atTop 1] with x hn
  have N : (1:ℝ)<x.1 := Nat.one_lt_cast.mpr hn
  have H := root_positive τ s x (Nat.zero_lt_one.trans hn)
  change s*(Real.log ((x.1:ℝ)*(hallRoot d (remGate τ x))^d)/Real.log x.1-1)=_
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos H _).ne',Real.log_rpow H,add_div,div_self (Real.log_pos N).ne']
  dsimp [d]; field_simp; ring

private theorem root_derivative {τ s : ℝ} (hs : s<1) :
    HasDerivAt (remRootRate τ) (if s≤1-τ then -1+τ^2/(1-s)^2 else 0) s := by
  let A := fun y : ℝ => 1-y+τ^2/(1-y)-remFree τ
  let B := fun _ : ℝ => 2*τ-remFree τ
  have den : 1-s≠0 := (sub_pos.mpr hs).ne'
  have da : HasDerivAt A (-1+τ^2/(1-s)^2) s := by
    have d1 := (hasDerivAt_id s).const_sub (1:ℝ)
    convert (d1.add ((hasDerivAt_const s (τ^2)).div d1 den)).sub_const (remFree τ) using 1 <;> simp <;> ring
  have db : HasDerivAt B 0 s := hasDerivAt_const _ _
  rcases lt_trichotomy s (1-τ) with h|h|h
  · rw [if_pos h.le]; apply da.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy; exact if_pos hy.le
  · have ht : τ≠0 := by linarith
    have matchVal : A s=B s := by dsimp [A,B]; rw [show 1-s=τ by linarith] <;> field_simp [ht] <;> ring
    have r : -1+τ^2/(1-s)^2=0 := by rw [show 1-s=τ by linarith] <;> field_simp [ht] <;> ring
    rw [if_pos h.le,r]; rw [r] at da
    have dl : HasDerivWithinAt (remRootRate τ) 0 (Iic s) s :=
      da.hasDerivWithinAt.congr_of_mem (fun y hy => if_pos (hy.trans_eq h)) self_mem_Iic
    have dr : HasDerivWithinAt (remRootRate τ) 0 (Ici s) s := by
      apply db.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy; rcases eq_or_lt_of_le hy with he|hlt
      · rw [←he]; exact (if_pos h.le).trans matchVal
      · exact if_neg (by linarith)
    exact (dl.union dr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [if_neg h.not_ge]; apply db.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy; exact if_neg hy.not_ge

private theorem active_slope_limit {α : Type*} {F : Filter α} (g : ℝ → α → ℝ) (h : ℝ → ℝ) (k : α → ℝ)
    {s c : ℝ} (hs : s∈Ioo (0:ℝ) 1) (der : HasDerivAt h c s)
    (lim : ∀ t∈Ioo (0:ℝ) 1, Tendsto (g t) F (𝓝 (h t)))
    (support : ∀ t∈Ioo (0:ℝ) 1, ∀ᶠ x in F, g s x-(t-s)*k x≤g t x) :
    Tendsto k F (𝓝 (-c)) := by
  apply tendsto_order.mpr; constructor
  · intro r hr
    have D := (hasDerivAt_iff_tendsto_slope_left_right.mp der).2
    obtain ⟨t,⟨H,ht⟩,ts⟩ := ((D.eventually (gt_mem_nhds (show c< -r by linarith))).and
      (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hs.1 hs.2))).and (self_mem_nhdsWithin (s:=Ioi s)) |>.exists
    rw [slope_def_field] at H
    have L := ((lim t ht).sub (lim s hs)).div_const (t-s)
    filter_upwards [L.eventually (gt_mem_nhds H),support t ht] with x Hx S
    have hh := (div_lt_iff₀ (sub_pos.mpr ts)).mp Hx
    by_contra! bad; nlinarith [mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr ts.le)]
  · intro r hr
    have D := (hasDerivAt_iff_tendsto_slope_left_right.mp der).1
    obtain ⟨t,⟨H,ht⟩,ts⟩ := ((D.eventually (lt_mem_nhds (show -r<c by linarith))).and
      (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hs.1 hs.2))).and (self_mem_nhdsWithin (s:=Iio s)) |>.exists
    rw [slope_def_field] at H
    have L := ((lim t ht).sub (lim s hs)).div_const (t-s)
    filter_upwards [L.eventually (lt_mem_nhds H),support t ht] with x Hx S
    have hh := (lt_div_iff_of_neg (sub_neg.mpr ts)).mp Hx
    by_contra! bad; nlinarith [mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr ts.le)]

/-- Every maximizing REM cut has this cardinality exponent, including at the critical
    point. The statement is about log cardinality; tightness is a stronger property. -/
theorem rem_bottleneck_size {τ s : ℝ} (ht : 0≤τ) (hs : 0 < s) (hs1 : s<1)
    (S : (x : Environment) → Finset (Fin x.1))
    (active : ∀ᶠ x in typical 1, hallRoot (1/s) (remGate τ x) =
      mass (remGate τ x) (S x)/((S x).card:ℝ)^s) :
    Tendsto (fun x : Environment => Real.log (S x).card/Real.log x.1) (typical 1)
      (𝓝 (if τ≤1-s then 1-(τ/(1-s))^2 else 0)) := by
  let g := fun t (x : Environment) => Real.log (hallRoot (1/t) (remGate τ x))/Real.log x.1
  have H := active_slope_limit (F:=typical 1) g (remRootRate τ) (fun x : Environment => Real.log (S x).card/Real.log x.1)
    (s:=s) ⟨hs,hs1⟩ (root_derivative hs1) (fun t p => rem_root_limit ht p.1 p.2) (by
      intro t _; filter_upwards [active,(typical_size 1).eventually_gt_atTop 1] with x eqn hn
      let N := (x.1:ℝ)
      let K := ((S x).card:ℝ)
      let P := mass (remGate τ x) (S x)
      have hN : 1<N := Nat.one_lt_cast.mpr hn
      have hR := root_positive τ s x (Nat.zero_lt_one.trans hn)
      have hP : 0<P := by
        by_contra! hh; rw [eqn] at hR; exact hR.not_ge (div_nonpos_of_nonpos_of_nonneg hh (by positivity))
      have hK : 0<K := by
        by_contra! hh
        have hk0 : ((S x).card:ℝ)=0 := le_antisymm hh (Nat.cast_nonneg _)
        have zero : (S x).card=0 := by exact_mod_cast hk0
        have empty := card_eq_zero.mp zero
        dsimp [P] at hP; simp [empty,mass] at hP
      have bound := le_sup' (fun v : Finset (Fin x.1) => mass (remGate τ x) v/(v.card:ℝ)^(1/(1/t))) (mem_univ (S x))
      have test : P/K^t ≤ hallRoot (1/t) (remGate τ x) := by simpa only [hallRoot,P,K,one_div,inv_inv] using bound
      have logle := Real.log_le_log (div_pos hP (Real.rpow_pos_of_pos hK _)) test
      change Real.log _/Real.log N-(t-s)*(Real.log K/Real.log N)≤Real.log _/Real.log N
      rw [eqn]; change Real.log (P/K^s)/_ - _ ≤ _
      rw [Real.log_div hP.ne' (Real.rpow_pos_of_pos hK _).ne',Real.log_rpow hK]
      rw [Real.log_div hP.ne' (Real.rpow_pos_of_pos hK _).ne',Real.log_rpow hK] at logle
      apply le_trans _ (div_le_div_of_nonneg_right logle (Real.log_pos hN).le); ring_nf; rfl)
  convert H using 2
  by_cases h : τ≤1-s
  · rw [if_pos h,if_pos (show s≤1-τ by linarith),div_pow]; ring
  · rw [if_neg h,if_neg (show ¬s≤1-τ by linarith)]; ring
end MoeStraggler
