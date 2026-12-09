module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Excess demand inside the most deficient subcut, including the empty cut. -/
noncomputable def envelope (f : Finset ι → ℝ) (v : Finset ι) : ℝ :=
  v.powerset.sup' ⟨∅, mem_powerset.mpr (empty_subset _)⟩ f

omit [DecidableEq ι] in
theorem le_envelope (f : Finset ι → ℝ) {s v : Finset ι} (h : s ⊆ v) :
    f s ≤ envelope f v := le_sup' f (mem_powerset.mpr h)

omit [DecidableEq ι] in
theorem envelope_attained (f : Finset ι → ℝ) (v : Finset ι) :
    ∃ s ⊆ v, f s = envelope f v := by
  obtain ⟨s, hs, he⟩ := exists_mem_eq_sup' (s := v.powerset)
    (⟨∅, mem_powerset.mpr (empty_subset _)⟩) f
  exact ⟨s, mem_powerset.mp hs, he.symm⟩

def Supermod (f : Finset ι → ℝ) : Prop :=
  ∀ a b, f a + f b ≤ f (a ∪ b) + f (a ∩ b)

/-- Each new coordinate receives precisely the increment of the running envelope. -/
theorem cover_extension {f : Finset ι → ℝ} (hf : Supermod f) (v : Finset ι)
    (i : ι) (hi : i ∉ v) (r : ι → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hc : ∀ s ⊆ v, f s ≤ ∑ j ∈ s, r j) :
    let x := envelope f (insert i v) - envelope f v
    0 ≤ x ∧ ∀ s ⊆ insert i v, f s ≤ ∑ j ∈ s, Function.update r i x j := by
  classical
  dsimp only
  obtain ⟨a, ha, he⟩ := envelope_attained f v
  have hv := le_envelope f (ha.trans (subset_insert i v))
  constructor
  · linarith
  intro s hs
  by_cases his : i ∈ s
  · have hsub : s.erase i ⊆ v := by grind
    have hint : s ∩ a ⊆ s.erase i := by grind
    have hsum := sum_le_sum_of_subset_of_nonneg hint (fun j _ _ => hr j)
    have hfi := hc (s ∩ a) (hint.trans hsub)
    have hfu := le_envelope f (union_subset hs (ha.trans (subset_insert i v)))
    have hmod := hf s a
    have hsep : ∑ j ∈ s.erase i, Function.update r i (envelope f (insert i v) - envelope f v) j = ∑ j ∈ s.erase i, r j := by
      apply sum_congr rfl
      intro j hj
      exact Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [← sum_erase_add _ _ his, hsep, Function.update_self]
    linarith
  · have hsub : s ⊆ v := by grind
    calc f s ≤ ∑ j ∈ s, r j := hc s hsub
         _ = _ := by apply sum_congr rfl; intro j hj; rw [Function.update_of_ne (by grind : j ≠ i)]

theorem minimum_cover {f : Finset ι → ℝ} (hf : Supermod f) (h0 : f ∅ = 0)
    (v : Finset ι) : ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧
    (∑ i ∈ v, r i) = envelope f v ∧ ∀ s ⊆ v, f s ≤ ∑ i ∈ s, r i := by
  classical
  induction v using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [envelope, h0], by simp [h0]⟩
  | @insert i v hi ih =>
    obtain ⟨r, hr, he, hc⟩ := ih
    let x := envelope f (insert i v) - envelope f v
    obtain ⟨hx, hs⟩ := cover_extension hf v i hi r hr hc
    refine ⟨Function.update r i x, ?_, ?_, hs⟩
    · intro j; by_cases h : j = i <;> simp [h, hx, hr, x] at *
    · rw [sum_insert hi, Function.update_self]
      have : ∑ j ∈ v, Function.update r i x j = ∑ j ∈ v, r j := by
        apply sum_congr rfl; intro j hj; exact Function.update_of_ne (by grind) _ _
      rw [this, he]; simp [x]

/-- Joint continuous capacity/budget criterion. Includes arbitrary hyperedge demand. -/
theorem budget_iff {f : Finset ι → ℝ} (hf : Supermod f) (h0 : f ∅ = 0)
    (v : Finset ι) (R : ℝ) :
    (∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ v, r i) ≤ R ∧
      ∀ s ⊆ v, f s ≤ ∑ i ∈ s, r i) ↔ ∀ s ⊆ v, f s ≤ R := by
  constructor
  · rintro ⟨r, hr, hb, hc⟩ s hs
    exact (hc s hs).trans ((sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hr i)).trans hb)
  · intro h
    obtain ⟨r, hr, he, hc⟩ := minimum_cover hf h0 v
    obtain ⟨s, hs, hh⟩ := envelope_attained f v
    exact ⟨r, hr, he.le.trans (hh ▸ h s hs), hc⟩

/-- Pareto frontier of fractional copies and overflow allowance. A unit of slack
    buys exactly one unit of copy-equivalent deficit until all deficits vanish. -/
theorem budget_slack_iff {f : Finset ι → ℝ} (hf : Supermod f) (h0 : f ∅ = 0)
    (v : Finset ι) {R D : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D) :
    (∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ v, r i) ≤ R ∧
      ∀ s ⊆ v, f s ≤ (∑ i ∈ s, r i)+D) ↔ ∀ s ⊆ v, f s ≤ R+D := by
  constructor
  · rintro ⟨r,hpos,hb,hc⟩ s hs
    have h := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hpos i)
    linarith [hc s hs]
  · intro h
    by_cases hsum : R+D = 0
    · refine ⟨fun _ => 0,by simp,by simpa using hr,fun s hs => ?_⟩
      simp only [sum_const_zero,zero_add]; linarith [h s hs]
    obtain ⟨x,hx,hb,hc⟩ := (budget_iff hf h0 v (R+D)).mpr h
    let t := R/(R+D)
    have den : 0 < R+D := lt_of_le_of_ne (add_nonneg hr hd) (Ne.symm hsum)
    have t0 : 0 ≤ t := div_nonneg hr den.le
    have t1 : t ≤ 1 := (div_le_one den).mpr (by linarith)
    have prod : t*(R+D) = R := div_mul_cancel₀ _ hsum
    refine ⟨fun i => t*x i,fun i => mul_nonneg t0 (hx i),?_,?_⟩
    · rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left hb t0]
    · intro s hs; rw [← mul_sum]
      have bound := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hx i)).trans hb
      have hh := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr t1)
      nlinarith [hc s hs]

/-- The forced demand of one candidate set is supermodular. -/
theorem forced_supermod (edge : Finset ι) : Supermod (fun s => if edge ⊆ s then 1 else 0) := by
  intro a b
  dsimp only
  split_ifs <;> grind

/-- Demand measured in extra copies. Weights can be token counts or probabilities scaled by E/CF. -/
def deficit {κ : Type*} (types : Finset κ) (edge : κ → Finset ι) (mass : κ → ℝ)
    (s : Finset ι) : ℝ := (∑ t ∈ types, mass t * (if edge t ⊆ s then 1 else 0)) - s.card

theorem deficit_supermod {κ : Type*} (ts : Finset κ) (e : κ → Finset ι) (w : κ → ℝ)
    (hw : ∀ t ∈ ts, 0 ≤ w t) : Supermod (deficit ts e w) := by
  intro a b
  have h := sum_le_sum (s := ts) (fun t ht => mul_le_mul_of_nonneg_left (forced_supermod (e t) a b) (hw t ht))
  simp only [mul_add, sum_add_distrib] at h
  have hc : ((a ∪ b).card : ℝ) + (a ∩ b).card = a.card + b.card := by exact_mod_cast card_union_add_card_inter a b
  unfold deficit; linarith

theorem gate_budget_iff {κ : Type*} (ts : Finset κ) (e : κ → Finset ι) (w : κ → ℝ)
    (hw : ∀ t ∈ ts, 0 ≤ w t) (hne : ∀ t ∈ ts, (e t).Nonempty) (v : Finset ι) (R : ℝ) :
    (∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ v, r i) ≤ R ∧
      ∀ s ⊆ v, deficit ts e w s ≤ ∑ i ∈ s, r i) ↔ ∀ s ⊆ v, deficit ts e w s ≤ R := by
  apply budget_iff (deficit_supermod ts e w hw)
  simp only [deficit, card_empty, Nat.cast_zero, sub_zero]
  apply sum_eq_zero
  intro t ht; simp [(hne t ht).ne_empty]

end MoeStraggler
