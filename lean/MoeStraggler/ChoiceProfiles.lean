module
public import MoeStraggler.SupermodularAllocation

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

def mass (p : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, p i

omit [DecidableEq ι] in
theorem mass_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {s t : Finset ι} (h : s ⊆ t) :
    mass p s ≤ mass p t := sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hp i)

omit [DecidableEq ι] in
theorem mass_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset ι) :
    0 ≤ mass p s := sum_nonneg (fun i _ => hp i)

theorem product_supermod {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    Supermod (fun s => mass p s * mass q s) := by
  intro a b
  have addm (w : ι → ℝ) : mass w (a ∪ b) = mass w a + mass w b - mass w (a ∩ b) := by
    unfold mass
    linarith [sum_union_inter (s₁ := a) (s₂ := b) (f := w)]
  have h₁ := mul_nonneg (sub_nonneg.mpr (mass_mono hp (inter_subset_left (s₂ := b) (s₁ := a))))
    (sub_nonneg.mpr (mass_mono hq (inter_subset_right (s₁ := a) (s₂ := b))))
  have h₂ := mul_nonneg (sub_nonneg.mpr (mass_mono hp (inter_subset_right (s₁ := a) (s₂ := b))))
    (sub_nonneg.mpr (mass_mono hq (inter_subset_left (s₂ := b) (s₁ := a))))
  dsimp only; rw [addm p, addm q]; nlinarith

/-- Feasibility in units of mass per base replica, allowing fractional extra replicas. -/
def Feasible (v : Finset ι) (p q : ι → ℝ) (c R : ℝ) : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ v, r i) ≤ R ∧
    ∀ s ⊆ v, mass p s * mass q s ≤ c * (s.card + ∑ i ∈ s, r i)

theorem product_budget_iff (v : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {c R : ℝ} (hc : 0 < c) :
    Feasible v p q c R ↔ ∀ s ⊆ v, mass p s * mass q s ≤ c * (s.card + R) := by
  let f := fun s : Finset ι => mass p s * mass q s / c - s.card
  have hm : Supermod f := by
    intro a b
    have h := div_le_div_of_nonneg_right (product_supermod hp hq a b) hc.le
    have hc' : ((a ∪ b).card : ℝ) + (a ∩ b).card = a.card + b.card := by
      exact_mod_cast card_union_add_card_inter a b
    dsimp only at h; dsimp [f]; rw [add_div, add_div] at h; linarith
  have equiv (s : Finset ι) (b : ℝ) : f s ≤ b ↔ mass p s * mass q s ≤ c * (s.card+b) := by
    dsimp [f]; rw [sub_le_iff_le_add, div_le_iff₀ hc]; ring_nf
  unfold Feasible
  simp_rw [← equiv]
  exact budget_iff hm (by simp [f,mass]) v R

/-- Arbitrary rank misalignment costs at most the union of the two hottest groups. -/
theorem profile_union_bound (v : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {c R : ℝ} (hc : 0 < c)
    (feas : Feasible v p q c R) {s t : Finset ι} (hs : s ⊆ v) (ht : t ⊆ v) :
    mass p s * mass q t ≤ c * (((s ∪ t).card : ℝ) + R) := by
  apply le_trans _ ((product_budget_iff v hp hq hc).mp feas _ (union_subset hs ht))
  exact mul_le_mul (mass_mono hp subset_union_left) (mass_mono hq subset_union_right)
    (mass_nonneg hq t) (mass_nonneg hp _)

/-- A profile certificate needs only the separate marginal mass curves.
    Its feasible capacity differs from the true optimum by at most a factor of two. -/
def ProfileBound (v : Finset ι) (p q : ι → ℝ) (c R : ℝ) : Prop :=
  ∀ s ⊆ v, ∀ t ⊆ v, mass p s * mass q t ≤ c * ((max s.card t.card : ℕ) + R)

theorem profile_sandwich (v : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    (ProfileBound v p q c R → Feasible v p q c R) ∧
    (Feasible v p q c R → ProfileBound v p q (2*c) R) := by
  constructor
  · intro h; apply (product_budget_iff v hp hq hc).mpr; intro s hs; simpa using h s hs s hs
  · intro h s hs t ht
    have hcard : (s ∪ t).card ≤ 2 * max s.card t.card := by
      have := card_union_le s t
      omega
    have hreal : ((s ∪ t).card : ℝ) ≤ 2 * (max s.card t.card : ℕ) := by exact_mod_cast hcard
    have := profile_union_bound v hp hq hc h hs ht
    nlinarith [mul_le_mul_of_nonneg_left hreal hc.le, mul_nonneg hc.le hR]

end MoeStraggler
