module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset

/-- The two-choice Hall capacity and the second participation moment differ
    by at most a harmonic factor, for *every* sorted law. -/
theorem participation_sandwich (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (anti : Antitone p)
    (E : ℕ) :
    (∀ k ≤ E, (∑ i ∈ range k, p i)^2 ≤ k * ∑ i ∈ range E, (p i)^2) ∧
    (∀ H : ℝ, (∀ k ≤ E, (∑ i ∈ range k, p i)^2 ≤ k*H) →
      (∑ i ∈ range E, (p i)^2) ≤ H * ∑ i ∈ range E, (1:ℝ)/(i+1)) := by
  constructor
  · intro k hk
    have h := sq_sum_le_card_mul_sum_sq (s:=range k) (f:=p)
    rw [card_range] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => sq_nonneg (p i))) (by positivity))
  · intro H cuts; rw [mul_sum]; apply sum_le_sum
    intro i hi
    have hlow : ((i:ℝ)+1)*p i ≤ ∑ j ∈ range (i+1), p j := by
      calc _ = ∑ _j ∈ range (i+1), p i := by simp
           _ ≤ _ := sum_le_sum (fun j hj => anti (by have := mem_range.mp hj; omega))
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (hp i)) hlow 2
    have hcut := cuts (i+1) (mem_range.mp hi); push_cast at hcut
    have hi' : 0 < (i:ℝ)+1 := by positivity
    rw [mul_one_div,le_div_iff₀ hi']
    apply (mul_le_mul_iff_of_pos_right hi').mp
    nlinarith

/-- For every conjugate pair, the least prefix envelope A controls the
    participation moment up to the harmonic factor; Hölder gives the converse. -/
theorem renyi_prefix_envelope {d q : ℝ} (hdq : d.HolderConjugate q)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (anti : Antitone p) (E : ℕ) :
    (∀ k ≤ E, ∑ i ∈ range k, p i ≤
      (k:ℝ)^(1/d) * (∑ i ∈ range E, p i^q)^(1/q)) ∧
    (∀ A : ℝ, 0 ≤ A → (∀ k ≤ E, ∑ i ∈ range k, p i ≤ A*(k:ℝ)^(1/d)) →
      (∑ i ∈ range E, p i^q) ≤ A^q * ∑ i ∈ range E, (1:ℝ)/(i+1)) := by
  constructor
  · intro k hk
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (range k) (f:=fun _ => (1:ℝ)) (g:=p) hdq
      (fun _ _ => zero_le_one) (fun i _ => hp i)
    simp only [one_mul,Real.one_rpow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (hp i) _))
        (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => Real.rpow_nonneg (hp i) _))
        (one_div_nonneg.mpr hdq.symm.pos.le)) (Real.rpow_nonneg (by positivity) _))
  · intro A hA cuts; rw [mul_sum]; apply sum_le_sum
    intro i hi
    let k : ℝ := (i:ℝ)+1
    have hk : 0 < k := by dsimp [k]; positivity
    have low : k*p i ≤ ∑ j ∈ range (i+1), p j := by
      calc _ = ∑ _j ∈ range (i+1), p i := by simp [k]
           _ ≤ _ := sum_le_sum (fun j hj => anti (by have := mem_range.mp hj; omega))
    have high := cuts (i+1) (mem_range.mp hi)
    push_cast at high
    have h : p i ≤ A*k^(1/d)/k := (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact low.trans high)
    have hexp : (1/d-1)*q = -1 := by
      have he := hdq.inv_add_inv_eq_one
      rw [←one_div,←one_div] at he
      have hsub : 1/d-1 = -(1/q) := by linarith
      rw [hsub]; field_simp [hdq.symm.pos.ne']
    calc p i ^ q ≤ (A*k^(1/d)/k)^q := Real.rpow_le_rpow (hp i) h hdq.symm.pos.le
         _ = (A * k^(1/d-1))^q := by rw [Real.rpow_sub hk,Real.rpow_one]; congr 1; ring
         _ = A^q * k^((1/d-1)*q) := by rw [Real.mul_rpow hA (Real.rpow_nonneg hk.le _), Real.rpow_mul hk.le]
         _ = _ := by rw [hexp,Real.rpow_neg_one]; simp [k,one_div]

end MoeStraggler
