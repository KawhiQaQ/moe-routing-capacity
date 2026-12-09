module
public import MoeStraggler.SupermodularAllocation

@[expose] public section
namespace MoeStraggler
open Finset

private theorem pow_increment {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) (d : ℕ) :
    (a+t)^d - a^d ≤ (b+t)^d - b^d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (a+t)^n - a^n := sub_nonneg.mpr (pow_le_pow_left₀ ha (by linarith) n)
    have h₁ := mul_le_mul hab ih hp (ha.trans hab)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ a+t)
      (by linarith : a+t ≤ b+t) n) ht
    simp only [pow_succ]; nlinarith

theorem mass_power_supermod (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (d : ℕ) :
    Supermod (fun s => (∑ i ∈ s, p i)^d) := by
  intro a b
  let x := ∑ i ∈ a ∩ b, p i
  let y := ∑ i ∈ a, p i
  let z := ∑ i ∈ b, p i
  have hxy : x ≤ y := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => hp i)
  have hxz : x ≤ z := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hp i)
  have hx : 0 ≤ x := sum_nonneg (fun i _ => hp i)
  have h := pow_increment hx hxy (sub_nonneg.mpr hxz) d
  have hu : ∑ i ∈ a ∪ b, p i = y + (z-x) := by
    have := sum_union_inter (s₁ := a) (s₂ := b) (f := p)
    dsimp [x,y,z]; linarith
  rw [show x+(z-x)=z by ring] at h
  dsimp only; rw [hu]; change y^d + z^d ≤ (y+(z-x))^d + x^d; linarith

theorem sorted_prefix (p : ℕ → ℝ) (hp : Antitone p) (s : Finset ℕ) :
    ∑ i ∈ s, p i ≤ ∑ i ∈ range s.card, p i := by
  let e := s.orderEmbOfFin rfl
  have rank : ∀ j : Fin s.card, j.val ≤ e j := by
    rintro ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hn' : n < s.card := by omega
      have hl := e.strictMono (show (⟨n, hn'⟩ : Fin s.card) < ⟨n+1, hn⟩ by exact Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hl)
  conv_lhs => rw [← s.map_orderEmbOfFin_univ rfl, sum_map]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum (fun j _ => hp (rank j))

/-- Exact prefix feasibility, including the optimizing allocation; k=0 is harmless for d>0. -/
theorem prefix_budget_iff (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p)
    (d E : ℕ) (hd : d ≠ 0) (A R : ℝ) (hA : 0 ≤ A) :
    (∃ r : ℕ → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ range E, r i) ≤ R ∧
      ∀ s ⊆ range E, A * (∑ i ∈ s, p i)^d - s.card ≤ ∑ i ∈ s, r i) ↔
    ∀ k ≤ E, A * (∑ i ∈ range k, p i)^d ≤ k + R := by
  let f := fun s : Finset ℕ => A * (∑ i ∈ s, p i)^d - s.card
  have hm : Supermod f := by
    intro a b
    have h := mul_le_mul_of_nonneg_left (mass_power_supermod p hp d a b) hA
    have hc : ((a ∪ b).card : ℝ) + (a ∩ b).card = a.card + b.card := by
      exact_mod_cast card_union_add_card_inter a b
    dsimp [f] at *; linarith
  change (∃ r : ℕ → ℝ, _ ∧ _ ∧ ∀ s ⊆ range E, f s ≤ _) ↔ _
  rw [budget_iff hm (by simp [f, hd])]
  constructor
  · intro h k hk
    have hh := h (range k) (range_mono hk)
    simpa [f, sub_le_iff_le_add, add_comm R] using hh
  · intro h s hsub
    have hk : s.card ≤ E := by simpa using card_le_card hsub
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg (fun i _ => hp i)) (sorted_prefix p hs s) d) hA
    dsimp [f]; linarith [h s.card hk]

end MoeStraggler
