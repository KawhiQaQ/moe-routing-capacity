module
public import MoeStraggler.REMEdge

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private theorem two_parts {n : ℕ} (f : Fin n → ℝ) (hot : Finset (Fin n)) (S : Finset (Fin n))
    (h1 : ∀ i, f i≤1) :
    mass f S ≤ (hot.card:ℝ)+∑ i∈S, (if i∈hot then 0 else f i) := by
  have h := sum_le_sum (s:=S) (fun i _ => show f i ≤ (if i∈hot then (1:ℝ) else 0)+(if i∈hot then 0 else f i) by
    by_cases hi : i∈hot <;> simp [hi,h1])
  rw [sum_add_distrib] at h
  apply h.trans; apply add_le_add_left
  have H := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun i => if i∈hot then (1:ℝ) else 0)
    (fun i _ _ => by split <;> norm_num)
  simpa using H

private theorem cut_card_bound {n : ℕ} {d q K : ℝ} (conj : d.HolderConjugate q)
    (f : Fin n → ℝ) (hot S : Finset (Fin n)) (pos : ∀ i, 0≤f i) (h1 : ∀ i, f i≤1)
    (hhot : (hot.card:ℝ)≤K)
    (cold : ∑ i, (if i∈hot then 0 else f i)^q ≤ (1/2:ℝ)^q)
    (active : (S.card:ℝ)^(1/d) ≤ mass f S) : (S.card:ℝ)≤(2*K)^d := by
  let g := fun i => if i∈hot then 0 else f i
  have ng (i) : 0≤g i := by dsimp [g]; split <;> simp [pos]
  have hold := Real.inner_le_Lp_mul_Lq_of_nonneg S (f:=fun _ => (1:ℝ)) (g:=g) conj
    (fun _ _ => zero_le_one) (fun i _ => ng i)
  simp only [one_mul,Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at hold
  have sm : ∑ i∈S,(g i)^q≤(1/2:ℝ)^q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Real.rpow_nonneg (ng i) q)).trans cold
  have norm := Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (ng i) q) sm (one_div_nonneg.mpr conj.symm.pos.le)
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),mul_one_div_cancel conj.symm.pos.ne',Real.rpow_one] at norm
  have rhs := mul_le_mul_of_nonneg_left norm (Real.rpow_nonneg (Nat.cast_nonneg S.card) (1/d))
  have all := (active.trans (two_parts f hot S h1)).trans (add_le_add hhot (hold.trans rhs))
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg S.card) (1/d))
    (show (S.card:ℝ)^(1/d)≤2*K by linarith) conj.pos.le
  rwa [←Real.rpow_mul (Nat.cast_nonneg S.card),one_div_mul_cancel conj.pos.ne',Real.rpow_one] at h

theorem hot_card {n : ℕ} (z : Fin n → ℝ) (a : ℝ) :
    (((univ.filter fun i => a<z i).card):ℝ)=hits a z := by
  unfold hits
  simp only [Set.indicator_apply,Set.mem_Ioi]
  rw [←sum_filter]; simp

private theorem edge_relative {n : ℕ} (z : Fin n → ℝ) (j : Fin n) {τ q L t u : ℝ}
    (ht : t≤z j) (hτ : 0≤τ) (hq : 0<q) (hL : 0≤L) :
    (∑ i, (if t-u/L<z i then 0 else Real.exp (τ*L*(z i-z j)))^q) ≤ edgeCold (q*τ) L t u z := by
  apply sum_le_sum; intro i _
  by_cases h : t-u/L<z i
  · simp [h,Set.indicator_of_notMem (show z i∉Iic (t-u/L) from not_le.mpr h),Real.zero_rpow hq.ne']
  · rw [if_neg h,indicator_of_mem (show z i∈Iic (t-u/L) from le_of_not_gt h),←Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_left ht (z i)) (mul_nonneg (mul_nonneg hq.le hτ) hL)
    linarith only [show τ*L*(z i-z j)*q=(q*τ)*L*(z i-z j) by ring,H]

private theorem scale_gate {n : ℕ} (z : Fin n → ℝ) (j : Fin n) (τ : ℝ) (i : Fin n) :
    remGate τ ⟨n,z⟩ i=Real.exp (τ*extremeScale n*(z i-z j))*remGate τ ⟨n,z⟩ j := by
  unfold remGate; rw [←mul_div_assoc,←Real.exp_add]; congr 2; ring

private theorem peak_test {n : ℕ} {d : ℝ} (z : Fin n → ℝ) (j : Fin n) (τ : ℝ) (S : Finset (Fin n))
    (active : hallRoot d (remGate τ ⟨n,z⟩)=mass (remGate τ ⟨n,z⟩) S/(S.card:ℝ)^(1/d)) :
    (S.card:ℝ)^(1/d) ≤ mass (fun i => Real.exp (τ*extremeScale n*(z i-z j))) S := by
  have : Nonempty (Fin n) := ⟨j⟩
  let p := remGate τ ⟨n,z⟩
  have jp : 0<p j := div_pos (Real.exp_pos _) (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)
  have hs : p j≤hallRoot d p := by
    have H := le_sup' (fun v : Finset (Fin n) => mass p v/(v.card:ℝ)^(1/d)) (mem_univ ({j} : Finset (Fin n)))
    simpa only [hallRoot,mass,sum_singleton,Finset.card_singleton,Nat.cast_one,Real.one_rpow,div_one] using H
  rw [active] at hs
  have hn : S.Nonempty := by
    by_contra! he; simp [he,mass] at hs; linarith
  have H := (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn.card_pos) _)).mp hs
  have eqn : mass p S=mass (fun i => Real.exp (τ*extremeScale n*(z i-z j))) S*p j := by
    unfold mass; rw [sum_mul]; exact sum_congr rfl fun i _ => scale_gate z j τ i
  change _ ≤ mass p S at H; rw [eqn,mul_comm (p j)] at H
  exact (mul_le_mul_iff_left₀ jp).mp H

/-- In the strict frozen phase every maximizing cut has tight cardinality.
    The probability quantifier is uniform in the optimizing cut and expert count. -/
theorem rem_frozen_cut_tight {τ d q : ℝ} (conj : d.HolderConjugate q) (ht : 0≤τ)
    (frozen : 1<q*τ) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (envLaw 1 n).real {z | ∃ S : Finset (Fin n),
      hallRoot d (remGate τ ⟨n,z⟩)=mass (remGate τ ⟨n,z⟩) S/(S.card:ℝ)^(1/d) ∧ C<(S.card:ℝ)}≤ε := by
  classical
  obtain ⟨K,hK,h⟩ := rem_edge_certificate frozen (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) q) he
  refine ⟨(2*K)^d,?_⟩
  filter_upwards [h] with n good
  apply le_trans (measureReal_mono (μ:=envLaw 1 n) ?_) good
  rintro z ⟨S,ha,big⟩ ⟨t,u,⟨i,hi⟩,count,cold⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j,_,maxj⟩ := exists_max_image univ z univ_nonempty
  let L := extremeScale n
  let f := fun i => Real.exp (τ*L*(z i-z j))
  let hot := univ.filter fun i => t-u/L<z i
  have H := edge_relative (u:=u) z j (hi.le.trans (maxj i (mem_univ i))) ht conj.symm.pos (show 0≤L from Real.sqrt_nonneg _)
  apply big.not_ge
  apply cut_card_bound conj f hot S (fun _ => (Real.exp_pos _).le) _ ((hot_card z _).le.trans count) _ (peak_test z j τ S ha)
  · intro i; apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht (Real.sqrt_nonneg _)) (sub_nonpos.mpr (maxj i (mem_univ i)))
  · simpa only [hot,mem_filter,Finset.mem_univ,true_and,f] using H.trans cold

/-- Above the REM glass point at least one expert has order-one mass in probability. -/
theorem rem_glass_condensation {τ ε : ℝ} (ht : 1<τ) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, (envLaw 1 n).real {z | ∀ i, remGate τ ⟨n,z⟩ i<δ}≤ε := by
  classical
  obtain ⟨K,hK,h⟩ := rem_edge_certificate ht zero_lt_one he
  refine ⟨1/(K+1),by positivity,?_⟩
  filter_upwards [h] with n good
  apply le_trans (measureReal_mono (μ:=envLaw 1 n) ?_) good
  rintro z bad ⟨t,u,⟨i,hi⟩,count,cold⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j,_,maxj⟩ := exists_max_image univ z univ_nonempty
  let L := extremeScale n
  let f := fun i => Real.exp (τ*L*(z i-z j))
  let hot := univ.filter fun i => t-u/L<z i
  have H := edge_relative (τ:=τ) (q:=1) (u:=u) z j (hi.le.trans (maxj i (mem_univ i)))
    (zero_lt_one.trans ht).le zero_lt_one (show 0≤L from Real.sqrt_nonneg _)
  have H' : (∑ i, if i∈hot then 0 else f i)≤1 := by
    simpa only [hot,mem_filter,Finset.mem_univ,true_and,f,Real.rpow_one,one_mul] using H.trans (by simpa using cold)
  have total := (two_parts f hot univ (fun i => Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (zero_lt_one.trans ht).le (Real.sqrt_nonneg _)) (sub_nonpos.mpr (maxj i (mem_univ i)))))).trans
    (add_le_add ((hot_card z _).le.trans count) H')
  let p := remGate τ ⟨n,z⟩
  have jp : 0<p j := div_pos (Real.exp_pos _) (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)
  have full : (∑ i,p i)=1 := by
    dsimp only [p,remGate]; rw [←sum_div]; exact div_self (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty).ne'
  have eqn : mass f univ*p j=1 := (sum_mul _ _ _).trans ((sum_congr rfl (fun i _ => (scale_gate z j τ i).symm)).trans full)
  have hle := mul_le_mul_of_nonneg_right total jp.le
  rw [eqn] at hle; exact (not_lt_of_ge ((div_le_iff₀ (by linarith : 0<K+1)).mpr (by linarith))) (bad j)
end MoeStraggler
