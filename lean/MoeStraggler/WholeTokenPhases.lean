module
public import MoeStraggler.SampledCollapse
public import MoeStraggler.SampledPeak

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

/-- Actual unserved fraction when every expert has an integer token capacity. -/
noncomputable def wholeTokenLoss {B : ℕ → ℕ} (θ : ℝ) (y : BatchSample B) :=
  let n := y.1.1
  let cap := ⌊(B n:ℝ)*(n:ℝ)^(θ-1)⌋₊
  ∑ i, max 0 (observed y i-(cap:ℝ)/B n)

private theorem floor_bounds {B : ℕ → ℕ} (y : BatchSample B) (hB : 0<B y.1.1) (θ : ℝ) :
    empiricalLoss θ y ≤ wholeTokenLoss θ y ∧ wholeTokenLoss θ y ≤ 1 := by
  let n := y.1.1
  let c := (n:ℝ)^(θ-1)
  let t := B n
  have pt : 0<(t:ℝ) := Nat.cast_pos.mpr hB
  have c0 : 0≤c := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have count : ∑ i, observed y i=1 := by simp only [observed,←sum_div,count_total]; exact div_self pt.ne'
  constructor
  · apply sum_le_sum; intro i _; apply max_le_max_left; apply sub_le_sub_left
    apply (div_le_iff₀ pt).mpr; rw [mul_comm c]; exact Nat.floor_le (mul_nonneg pt.le c0)
  · rw [←count]; apply sum_le_sum; intro i _
    exact max_le (div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) pt.le)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) pt.le))

private theorem whole_zero_iff {B : ℕ → ℕ} (θ : ℝ) (y : BatchSample B) (hn : 0<B y.1.1) :
    wholeTokenLoss θ y=0 ↔ empiricalLoss θ y=0 := by
  let n := y.1.1
  let c := (n:ℝ)^(θ-1)
  let b := B n
  have bp : 0<(b:ℝ) := Nat.cast_pos.mpr hn
  have cc : 0≤(b:ℝ)*c := mul_nonneg bp.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  constructor
  · intro h; apply le_antisymm ((floor_bounds y hn θ).1.trans_eq h) (sum_nonneg fun _ _ => le_max_left _ _)
  · intro h; apply sum_eq_zero; intro i _
    have hi := single_le_sum (f:=fun i => max 0 (observed y i-c)) (fun i _ => le_max_left _ _) (mem_univ i)
    change _≤empiricalLoss θ y at hi
    have le : observed y i≤c := by linarith [hi,h,le_max_right 0 (observed y i-c)]
    let k := (univ.filter fun j => y.2 j=i).card
    have e : tokenCount i y.2=(k:ℝ) := by unfold tokenCount; rw [←sum_filter]; simp [k]
    change tokenCount i y.2/b≤c at le; rw [e] at le
    have kcap : k≤⌊(b:ℝ)*c⌋₊ := Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ bp).mp le)
    apply max_eq_left; apply sub_nonpos.mpr
    change tokenCount i y.2 / b ≤ (⌊(b:ℝ)*c⌋₊:ℝ)/b
    rw [e]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr kcap) bp.le

theorem whole_token_bulk {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (low : θ<a)
    (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 0<B n) :
    Tendsto (wholeTokenLoss (B:=B) θ) (sampled a hb B) (𝓝 1) := by
  have size := (typical_size a).comp (sampled_environment a hb B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (empirical_bulk_collapse hb hab low B hB) tendsto_const_nhds
  · filter_upwards [size.eventually hB] with y h; exact (floor_bounds y h θ).1
  · filter_upwards [size.eventually hB] with y h; exact (floor_bounds y h θ).2

theorem whole_token_zero {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1) {θ : ℝ}
    (high : 2*Real.sqrt a/(1+Real.sqrt a)<θ) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) :
    ∀ᶠ y in sampled a hb B, wholeTokenLoss θ y=0 := by
  have size := (typical_size a).comp (sampled_environment a hb B)
  filter_upwards [size.eventually hB,size.eventually_gt_atTop 0,empirical_zero_overflow ha hb hab B hB high] with y hy pos zero
  exact (whole_zero_iff θ y (pos.trans_le hy)).mpr zero

theorem shifted_cap (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) {v θ : ℝ} (hv : 0<v) (less : v<θ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(v-1) ≤ (⌊(B n:ℝ)*(n:ℝ)^(θ-1)⌋₊:ℝ)/B n := by
  filter_upwards [power_gap (by linarith : v-1<θ-1),hB,eventually_gt_atTop 1] with n gap h hn
  have np : (1:ℝ)<n := Nat.one_lt_cast.mpr hn
  have n0 := zero_lt_one.trans np
  have bpos : 0<(B n:ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans hn).trans_le h
  have P : 1≤(B n:ℝ)*(n:ℝ)^(v-1) := by
    calc 1 ≤ (n:ℝ)^v := Real.one_le_rpow np.le hv.le
         _ = (n:ℝ)^(v-1)*(n:ℝ) := by rw [←Real.rpow_add_one n0.ne']; ring_nf
         _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have H := mul_le_mul_of_nonneg_left gap.le bpos.le
  have fl := Nat.lt_floor_add_one ((B n:ℝ)*(n:ℝ)^(θ-1))
  exact (le_div_iff₀ bpos).mpr (by linarith)

theorem whole_token_rare {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1) {θ : ℝ}
    (low : (a:ℝ)<θ) (high : θ<2*Real.sqrt a/(1+Real.sqrt a)) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) :
    Tendsto (fun y : BatchSample B => Real.log (wholeTokenLoss θ y)/Real.log y.1.1) (sampled a hb B)
      (𝓝 (-(Real.sqrt b-Real.sqrt (1-θ))^2/(a:ℝ))) := by
  let f := fun t : ℝ => -(Real.sqrt b-Real.sqrt (1-t))^2/(a:ℝ)
  have size := (typical_size a).comp (sampled_environment a hb B)
  have near := empirical_rare_loss_exponent ha hb hab B hB low high
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have neg : f θ<0 := by
    have hh := (Real.sqrt_lt_sqrt_iff_of_pos (show 0<(b:ℝ) from hb)).mpr (show 1-θ<(b:ℝ) by linarith)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hh))) ha
  have pos : ∀ᶠ y in sampled a hb B, 0<empiricalLoss θ y := by
    filter_upwards [near.eventually (gt_mem_nhds neg)] with y h
    have nn : 0≤empiricalLoss θ y := sum_nonneg fun _ _ => le_max_left _ _
    exact lt_of_le_of_ne nn (fun H => by rw [←H,Real.log_zero,zero_div] at h; exact h.false)
  apply tendsto_order.mpr; constructor
  · intro r hr
    filter_upwards [near.eventually (lt_mem_nhds hr),pos,size.eventually_gt_atTop 1,size.eventually hB] with y h pp hn hb'
    apply h.trans_le; apply div_le_div_of_nonneg_right _ (Real.log_pos (Nat.one_lt_cast.mpr hn)).le
    exact Real.log_le_log pp (floor_bounds y ((Nat.zero_lt_one.trans hn).trans_le hb') θ).1
  · intro r hr
    have ct : Continuous f := by dsimp [f]; fun_prop
    have ev := ct.continuousAt.tendsto.eventually (gt_mem_nhds (show f θ<r from hr))
    obtain ⟨v,⟨h,hv⟩,hvθ⟩ := ((eventually_nhdsWithin_of_eventually_nhds (ev.and (lt_mem_nhds low))).and
      (self_mem_nhdsWithin (s:=Iio θ))).exists
    have up := (empirical_rare_loss_exponent ha hb hab B hB hv (hvθ.trans high)).eventually (gt_mem_nhds h)
    filter_upwards [up,pos,size.eventually_gt_atTop 1,size.eventually hB,size.eventually (shifted_cap B hB ((show 0<(a:ℝ) from ha).trans hv) hvθ)] with y h pp hn hb' cap
    apply lt_of_le_of_lt _ h; apply div_le_div_of_nonneg_right _ (Real.log_pos (Nat.one_lt_cast.mpr hn)).le
    apply Real.log_le_log (pp.trans_le (floor_bounds y ((Nat.zero_lt_one.trans hn).trans_le hb') θ).1)
    exact sum_le_sum (fun i _ => max_le_max_left _ (sub_le_sub_left cap _))
end MoeStraggler
