module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]

/-- Contexts can have arbitrary dependence across experts. Balanced inclusion
    means each expert is in the hot cut with marginal probability π. -/
theorem blind_cut_mean (w : ω → ℝ) (hot : ω → Finset ι) (r : ι → ℝ) {π : ℝ}
    (incl : ∀ i, (∑ o, if i ∈ hot o then w o else 0) = π) :
    (∑ o, w o * ∑ i ∈ hot o, r i) = π * ∑ i, r i := by
  classical
  have expand (o : ω) : w o * ∑ i ∈ hot o, r i = ∑ i, (if i ∈ hot o then w o else 0)*r i := by
    simp [ite_mul,mul_sum]
  simp_rw [expand]; rw [sum_comm]; simp_rw [← sum_mul, incl]; rw [mul_sum]

/-- With fixed static extra capacity, the probability of supplying t or more
    extra units to the random bottleneck is at most π R / t. -/
theorem blind_cut_tail (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hot : ω → Finset ι)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) {π : ℝ}
    (incl : ∀ i, (∑ o, if i ∈ hot o then w o else 0) = π) (t : ℝ) :
    t * (∑ o, if t ≤ ∑ i ∈ hot o, r i then w o else 0) ≤ π * ∑ i, r i := by
  rw [← blind_cut_mean w hot r incl, mul_sum]
  apply sum_le_sum; intro o _
  split_ifs with h
  · nlinarith [mul_le_mul_of_nonneg_left h (hw o)]
  · simp only [mul_zero]; exact mul_nonneg (hw o) (sum_nonneg (fun i _ => hr i))

omit [DecidableEq ι] in
/-- A feasible fractional allocation can always be rounded at the same budget
    with a factor of two on service capacity, since every expert has a base copy. -/
theorem round_hardware (r : ι → ℝ) (hr : ∀ i, 1 ≤ r i) :
    (∀ i, 1 ≤ ⌊r i⌋₊) ∧ ((∑ i, (⌊r i⌋₊ : ℝ)) ≤ ∑ i, r i) ∧
    ∀ s : Finset ι, (∑ i ∈ s, r i) ≤ 2 * ∑ i ∈ s, (⌊r i⌋₊ : ℝ) := by
  have h1 (i : ι) : 1 ≤ ⌊r i⌋₊ := (Nat.le_floor (by exact_mod_cast hr i))
  refine ⟨h1, sum_le_sum (fun i _ => Nat.floor_le (by linarith [hr i])), ?_⟩
  intro s; rw [mul_sum]; apply sum_le_sum; intro i _
  have h := Nat.lt_floor_add_one (r i)
  have hh : (1:ℝ) ≤ ⌊r i⌋₊ := by exact_mod_cast h1 i
  linarith

end MoeStraggler
