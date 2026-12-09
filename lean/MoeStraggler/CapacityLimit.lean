module
public import MoeStraggler.PowerLawPhase

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology

/-- The infimum is over actual whole copies and all candidate-set cuts. -/
noncomputable def integerCF {n : ℕ} (p q : Fin n → ℝ) (R : ℕ) : ℝ :=
  sInf {G : ℝ | 0 < G ∧ ∃ m : Fin n → ℕ, (∀ i, 1 ≤ m i) ∧ (∑ i, m i) ≤ n+R ∧
    ∀ s : Finset (Fin n), mass p s * mass q s ≤ (G/n)*∑ i ∈ s, (m i:ℝ)}

theorem integerCF_bounds {n R : ℕ} {p q : Fin n → ℝ} {a b : ℝ}
    (hp : RankPower univ p a) (hq : RankPower univ q b) (ha : 0<a) (hb : 0<b)
    (hr : 0<R) (hn : R≤n) :
    let C := max 1 (((R:ℝ)/n)^(a+b-1))
    C/3 ≤ integerCF p q R ∧ integerCF p q R ≤ 2*C := by
  intro C
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hn
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S := {G : ℝ | 0 < G ∧ ∃ m : Fin n → ℕ, (∀ i, 1 ≤ m i) ∧ (∑ i, m i) ≤ n+R ∧
    ∀ s : Finset (Fin n), mass p s * mass q s ≤ (G/n)*∑ i ∈ s, (m i:ℝ)}
  have mem : 2*C ∈ S := by
    refine ⟨by positivity,?_⟩
    simpa [C] using power_law_whole_copies hp hq ha hb hr (by simpa)
  have low : C/3 ∈ lowerBounds S := by
    rintro G ⟨hG,m,h1,hs,hcut⟩
    have hf : Feasible univ p q (G/n) R := by
      refine ⟨fun i => (m i:ℝ)-1,fun i => by exact sub_nonneg.mpr (by exact_mod_cast h1 i),?_,?_⟩
      · rw [sum_sub_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        have h : (∑ i, (m i:ℝ)) ≤ (n:ℝ)+R := by exact_mod_cast hs
        linarith
      · intro s _; simpa [sum_sub_distrib] using hcut s
    have H := (power_law_phase univ hp hq ha hb hr (by simpa)).2
    simp only [card_univ,Fintype.card_fin] at H
    have := H G hG hf
    dsimp [C]; linarith
  exact ⟨le_csInf ⟨_,mem⟩ low,csInf_le ⟨_,low⟩ mem⟩

private theorem log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Multiplicative constants drop out of the logarithmic exponent. -/
theorem constant_factor_limit {F G : ℕ → ℝ} {l u z : ℝ} (hl : 0<l) (hu : 0<u)
    (hpos : ∀ᶠ n in atTop, 0<F n)
    (h : ∀ᶠ n in atTop, l*F n ≤ G n ∧ G n ≤ u*F n)
    (lim : Tendsto (fun n => Real.log (F n)/Real.log n) atTop (𝓝 z)) :
    Tendsto (fun n => Real.log (G n)/Real.log n) atTop (𝓝 z) := by
  have side (c : ℝ) (hc : 0<c) :
      Tendsto (fun n : ℕ => Real.log (c*F n)/Real.log n) atTop (𝓝 z) := by
    have k : Tendsto (fun n : ℕ => Real.log c/Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop log_nat_atTop
    apply (show Tendsto (fun n : ℕ => Real.log c/Real.log n+Real.log (F n)/Real.log n) atTop (𝓝 z)
      by simpa using k.add lim).congr'
    filter_upwards [hpos] with n hn
    rw [Real.log_mul hc.ne' hn.ne',add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (side l hl) (side u hu)
  · filter_upwards [h,hpos,eventually_gt_atTop 1] with n hh hF hn
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hl hF) hh.1)
      (Real.log_nonneg (by exact_mod_cast hn.le))
  · filter_upwards [h,hpos,eventually_gt_atTop 1] with n hh hF hn
    exact div_le_div_of_nonneg_right (Real.log_le_log ((mul_pos hl hF).trans_le hh.1) hh.2)
      (Real.log_nonneg (by exact_mod_cast hn.le))

noncomputable def powerBudget (r : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^r⌋₊

private theorem budget_bounds {r : ℝ} (hr : 0≤r) (hr1 : r≤1) {n : ℕ} (hn : 1≤n) :
    0 < powerBudget r n ∧ powerBudget r n ≤ n ∧
    (1/2:ℝ)*(n:ℝ)^r ≤ powerBudget r n ∧ (powerBudget r n:ℝ) ≤ (n:ℝ)^r := by
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have h1 := Real.one_le_rpow hN hr
  have hu := Real.rpow_le_rpow_of_exponent_le hN hr1
  rw [Real.rpow_one] at hu
  have pos : 1 ≤ powerBudget r n := (Nat.one_le_floor_iff _).mpr h1
  have floorle : (powerBudget r n:ℝ) ≤ (n:ℝ)^r := Nat.floor_le (by positivity)
  have nxt := Nat.lt_floor_add_one ((n:ℝ)^r)
  have pos' : (1:ℝ) ≤ powerBudget r n := by exact_mod_cast pos
  change (n:ℝ)^r < (powerBudget r n:ℝ)+1 at nxt
  exact ⟨pos,by exact_mod_cast floorle.trans hu,by linarith,floorle⟩

/-- End-to-end limit for the optimal physical (integer) placement. The two
    marginal rankings may be unrelated and may change at every size. -/
theorem integer_capacity_exponent (p q : (n : ℕ) → Fin n → ℝ) {a b r : ℝ}
    (ha : 0<a) (hb : 0<b) (hr : 0≤r) (hr1 : r≤1)
    (profiles : ∀ n, 1≤n → RankPower univ (p n) a ∧ RankPower univ (q n) b) :
    Tendsto (fun n : ℕ => Real.log (integerCF (p n) (q n) (powerBudget r n))/Real.log n)
      atTop (𝓝 ((1-r)*max 0 (1-a-b))) := by
  let B := powerBudget r
  let C := fun n : ℕ => max 1 (((B n:ℝ)/n)^(a+b-1))
  have eh : ∀ᶠ n : ℕ in atTop, 1<n := eventually_gt_atTop 1
  have base : Tendsto (fun n : ℕ => Real.log ((n:ℝ)^r)/Real.log n) atTop (𝓝 r) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eh] with n hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    rw [Real.log_rpow (by positivity),mul_div_cancel_right₀ _ (Real.log_pos hn').ne']
  have blim : Tendsto (fun n => Real.log (B n)/Real.log n) atTop (𝓝 r) := by
    apply constant_factor_limit (F:=fun n : ℕ => (n:ℝ)^r) (l:=1/2) (u:=1) (by norm_num) zero_lt_one _ _ base
    · filter_upwards [eh] with n hn; exact Real.rpow_pos_of_pos (by positivity) _
    · filter_upwards [eh] with n hn; simpa [B] using (budget_bounds hr hr1 hn.le).2.2
  have clim : Tendsto (fun n : ℕ => Real.log (C n)/Real.log n) atTop (𝓝 ((1-r)*max 0 (1-a-b))) := by
    have h := (tendsto_const_nhds (x:=(0:ℝ))).max ((blim.sub_const 1).const_mul (a+b-1))
    have target : max 0 ((a+b-1)*(r-1)) = (1-r)*max 0 (1-a-b) := by
      rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hr1),mul_zero]; ring_nf
    rw [←target]
    apply h.congr'
    filter_upwards [eh] with n hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    have hB : 0 < (B n:ℝ) := by exact_mod_cast (budget_bounds hr hr1 hn.le).1
    have hN := Real.log_pos hn'
    have hpow := Real.rpow_pos_of_pos (div_pos hB (by positivity : 0<(n:ℝ))) (a+b-1)
    change max 0 ((a+b-1)*(Real.log (B n)/Real.log n-1)) = _
    simp only [C]
    rw [show Real.log (max 1 (((B n:ℝ)/n)^(a+b-1))) = max 0 (Real.log (((B n:ℝ)/n)^(a+b-1))) by
      rcases le_total (1:ℝ) (((B n:ℝ)/n)^(a+b-1)) with h|h
      · rw [max_eq_right h,max_eq_right (Real.log_nonneg h)]
      · rw [max_eq_left h,max_eq_left (Real.log_nonpos hpow.le h),Real.log_one],←max_div_div_right hN.le,
      zero_div,Real.log_rpow (by positivity),Real.log_div hB.ne' (by positivity)]
    congr 1; field_simp
  apply constant_factor_limit (F:=C) (l:=1/3) (u:=2) (by norm_num) (by norm_num) _ _ clim
  · exact Filter.Eventually.of_forall fun n => zero_lt_one.trans_le (le_max_left _ _)
  · filter_upwards [eh] with n hn
    have ⟨hp,hq⟩ := profiles n hn.le
    have ⟨hR,hRE,_⟩ := budget_bounds hr hr1 hn.le
    convert integerCF_bounds hp hq ha hb hR hRE using 1; dsimp [C,B]; ring_nf
end MoeStraggler
