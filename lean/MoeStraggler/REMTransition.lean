module
public import MoeStraggler.HallLimit

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology

noncomputable def remGate (τ : ℝ) (x : Environment) (i : Fin x.1) :=
  Real.exp (τ*extremeScale x.1*x.2 i)/remPartition τ x.2

private theorem partition_pos {n : ℕ} (hn : 0<n) (τ : ℝ) (u : Fin n → ℝ) : 0 < remPartition τ u := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem rem_participation_rate {q τ : ℝ} (hq : 0<q) (ht : 0≤τ) :
    Tendsto (fun x : Environment => Real.log (∑ i, (remGate τ x i)^q)/Real.log x.1)
      (typical 1) (𝓝 (remFree (q*τ)-q*remFree τ)) := by
  have h := (rem_free_energy (mul_nonneg hq.le ht)).sub ((rem_free_energy ht).const_mul q)
  apply h.congr'
  filter_upwards [(typical_size 1).eventually_gt_atTop 0] with x hn
  have pos := partition_pos hn τ x.2
  have eqn : ∑ i, (remGate τ x i)^q = remPartition (q*τ) x.2/(remPartition τ x.2)^q := by
    simp only [remGate,Real.div_rpow (Real.exp_pos _).le pos.le,←sum_div]
    congr 1; apply sum_congr rfl; intro i _
    rw [←Real.exp_mul]; congr 1; ring
  rw [eqn,Real.log_div (partition_pos hn _ _).ne' (Real.rpow_pos_of_pos pos _).ne',
    Real.log_rpow pos]; ring

/-- All three branches of the unweighted Gaussian REM Hall phase diagram. -/
theorem rem_hall_transition {d τ : ℝ} (hd : 1<d) (ht : 0≤τ) :
    Tendsto (fun x : Environment => Real.log (hallCF d (remGate τ x))/Real.log x.1)
      (typical 1) (𝓝 (if τ≤1-1/d then d*τ^2/(d-1)
                       else if τ≤1 then 1-d*(1-τ)^2 else 1)) := by
  let q := d/(d-1)
  have conj : d.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hd).mpr rfl
  have non (x : Environment) (i : Fin x.1) : 0 ≤ remGate τ x i :=
    div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have pos : ∀ᶠ x in typical 1, 0 < ∑ i, (remGate τ x i)^q := by
    filter_upwards [(typical_size 1).eventually_gt_atTop 0] with x hn
    have : Nonempty (Fin x.1) := Fin.pos_iff_nonempty.mp hn
    exact sum_pos (fun _ _ => Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (partition_pos hn _ _)) _) univ_nonempty
  have h := hall_rate_of_moment conj (remGate τ) non pos (rem_participation_rate conj.symm.pos ht)
  convert h using 2
  have hq : 1<q := conj.symm.lt
  have hc : q*τ≤1 ↔ τ≤1-1/d := by
    dsimp [q]; rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hd)]
    have hD := zero_lt_one.trans hd
    rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,div_le_iff₀ hD]; constructor <;> intro H <;> nlinarith
  rw [conj.div_conj_eq_sub_one]
  by_cases h1 : τ≤1-1/d
  · have hT : τ≤1 := by linarith [one_div_pos.mpr (zero_lt_one.trans hd)]
    simp only [h1,hT,hc.mpr h1,remFree,ite_true]
    dsimp [q]; field_simp; ring
  · by_cases hT : τ≤1
    · simp only [h1,hT,hc.not.mpr h1,remFree,ite_false,ite_true]
      dsimp [q]; field_simp; ring
    · simp only [h1,hT,hc.not.mpr h1,remFree,ite_false]
      ring

end MoeStraggler
