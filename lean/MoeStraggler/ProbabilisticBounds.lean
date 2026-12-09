module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]
section Hall
variable {J V : Type*} [Fintype J] [DecidableEq V]

/-- Unit slots may represent arbitrary numbers of copies. Duplicate each expert slot in
    each eligible job's list. This version tests forced jobs on the destination side. -/
theorem slot_hall (edges : J → Finset V) :
    (∀ s : Finset V, (univ.filter (fun j => edges j ⊆ s)).card ≤ s.card) ↔
    ∃ f : J → V, Function.Injective f ∧ ∀ j, f j ∈ edges j := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' edges]
  constructor
  · intro h js
    apply le_trans _ (h (js.biUnion edges)); apply card_le_card
    intro j hj; exact mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem edges hj⟩
  · intro h s
    apply (h (univ.filter (fun j => edges j ⊆ s))).trans
    apply card_le_card; intro i hi
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).2 hij
end Hall

private theorem positive_square (x y : ℝ) :
    (max 0 (x+y))^2 ≤ (max 0 x)^2 + 2*max 0 x*y + y^2 := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 (x+y) with g|g <;>
    simp [h, g] <;> nlinarith [sq_nonneg (x+y), sq_nonneg y,
      mul_nonpos_of_nonpos_of_nonneg (show min x 0 ≤ 0 by simp) (show 0 ≤ max 0 (x+y) by simp)]

def potential (x : ι → ℝ) := ∑ i, (max 0 (x i))^2
def nextLoad (x : ι → ℝ) (j : ι) (c : ℝ) (i : ι) := x i + ((if i=j then 1 else 0)-c)

theorem step_potential (x : ι → ℝ) (j : ι) {c : ℝ} (hc : 0 ≤ c) :
    potential (nextLoad x j c) ≤ potential x + 2*(max 0 (x j)-c*∑ i, max 0 (x i)) +
      (1+Fintype.card ι*c^2) := by
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => positive_square (x i) ((if i=j then 1 else 0)-c))
  have alg (i : ι) : (max 0 (x i))^2 + 2 * max 0 (x i) * ((if i=j then 1 else 0)-c) +
        ((if i=j then 1 else 0)-c)^2 =
      (max 0 (x i))^2 + (if i=j then (2*max 0 (x j)+1-2*c) else 0)
        - 2*c*max 0 (x i) + c^2 := by split_ifs with hi <;> simp_all <;> ring
  simp_rw [alg] at h
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  unfold potential nextLoad at *; linarith

private theorem drift_of_score (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (g : ω → ι) (x : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : (∑ o, w o * max 0 (x (g o))) ≤ c * ∑ i, max 0 (x i)) :
    ∑ o, w o * potential (nextLoad x (g o) c) ≤ potential x + (1+Fintype.card ι*c^2) := by
  let a := fun i => max 0 (x i)
  change (∑ o, w o * a (g o)) ≤ c * ∑ i, a i at hg
  have hs := sum_le_sum (s := (univ : Finset ω)) (fun o _ => mul_le_mul_of_nonneg_left (step_potential x (g o) hc) (hw o))
  let K : ℝ := 1+Fintype.card ι*c^2
  have eqn (o : ω) : w o * (potential x + 2*(a (g o)-c*∑ i, a i)+K) =
      w o * (potential x - 2*c*∑ i, a i + K) + 2*(w o * a (g o)) := by ring
  change _ ≤ ∑ o, w o * (potential x + 2*(a (g o)-c*∑ i, a i)+K) at hs
  simp_rw [eqn] at hs
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hw1, one_mul] at hs
  change _ ≤ potential x + K; linarith

/-- Finite alphabet; the symbol may include the comparator's randomized choice. -/
theorem greedy_drift (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (alt g : ω → ι) (x : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ o, x (g o) ≤ x (alt o))
    (hcap : ∀ i, ∑ o, (if alt o = i then w o else 0) ≤ c) :
    ∑ o, w o * potential (nextLoad x (g o) c) ≤ potential x + (1+Fintype.card ι*c^2) := by
  let a := fun i => max 0 (x i)
  have ha (i : ι) : 0 ≤ a i := le_max_left _ _
  have he : (∑ o, w o * a (alt o)) = ∑ i, (∑ o, if alt o = i then w o else 0) * a i := by
    simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro o _
    simp [ite_mul]
  have hg : (∑ o, w o * a (g o)) ≤ c * ∑ i, a i := by
    calc _ ≤ ∑ o, w o * a (alt o) := sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (max_le_max_left _ (hmin o)) (hw o))
         _ = _ := he
         _ ≤ _ := by rw [mul_sum]; exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hcap i) (ha i))
  exact drift_of_score w hw hw1 g x hc hg

/-- Expectation over B iid finite symbols, defined by summing over the next symbol. -/
def rollout (w : ω → ℝ) (g : (ι → ℝ) → ω → ι) (c : ℝ) (pay : (ι → ℝ) → ℝ) :
    ℕ → (ι → ℝ) → ℝ
  | 0, x => pay x
  | n+1, x => ∑ o, w o * rollout w g c pay n (nextLoad x (g x o) c)

theorem finite_batch_potential (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (alt : ω → ι) (g : (ι → ℝ) → ω → ι) {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ (x : ι → ℝ) (o : ω), x (g x o) ≤ x (alt o))
    (hcap : ∀ i, ∑ o, (if alt o = i then w o else 0) ≤ c)
    (n : ℕ) (x : ι → ℝ) :
    rollout w g c potential n x ≤ potential x + n*(1+Fintype.card ι*c^2) := by
  induction n generalizing x with
  | zero => simp [rollout]
  | succ n ih =>
    have h := sum_le_sum (s := (univ : Finset ω)) (fun o _ => mul_le_mul_of_nonneg_left (ih (nextLoad x (g x o) c)) (hw o))
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul] at h
    simp only [rollout, Nat.cast_succ]
    linarith [greedy_drift w hw hw1 alt (g x) x hc (hmin x) hcap]

open MeasureTheory
private noncomputable def layer (a v : ℝ) : ℝ → ℝ := (Set.Ioc 0 a).indicator (fun _ => v)

private theorem layer_integrable (a v : ℝ) : Integrable (layer a v) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

private theorem layer_integral {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : ∫ t, layer a v t = v*a := by
  rw [layer, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le ha]
  simp [mul_comm]

/-- Integrate the Hall cuts of the level sets of the current queue heights.
    The comparator allocation need not be supplied or computed. -/
theorem score_of_cuts (w : ω → ℝ) (edges : ω → Finset ι) (g : ω → ι)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hge : ∀ o, g o ∈ edges o)
    (hmin : ∀ o i, i ∈ edges o → a (g o) ≤ a i) {c : ℝ}
    (cuts : ∀ s : Finset ι, (∑ o, if edges o ⊆ s then w o else 0) ≤ c*s.card) :
    ∑ o, w o * a (g o) ≤ c*∑ i, a i := by
  classical
  have point (t : ℝ) : ∑ o, layer (a (g o)) (w o) t ≤ ∑ i, layer (a i) c t := by
    by_cases ht : 0 < t
    · let s := univ.filter (fun i => t ≤ a i)
      have eqn (o : ω) : edges o ⊆ s ↔ t ≤ a (g o) := by
        constructor
        · intro h; exact (mem_filter.mp (h (hge o))).2
        · intro h i hi; exact mem_filter.mpr ⟨mem_univ _,h.trans (hmin o i hi)⟩
      have hh := cuts s
      simp_rw [eqn] at hh
      simpa [layer,Set.indicator, Set.mem_Ioc, ht, ← sum_filter, s, mul_comm] using hh
    · simp [layer,Set.indicator,Set.mem_Ioc,ht]
  have h := integral_mono (integrable_finsetSum univ (fun o _ => layer_integrable (a (g o)) (w o)))
    (integrable_finsetSum univ (fun i _ => layer_integrable (a i) c)) point
  rw [integral_finsetSum _ (fun o _ => layer_integrable (a (g o)) (w o)),
      integral_finsetSum _ (fun i _ => layer_integrable (a i) c)] at h
  simpa only [layer_integral (ha _), ← mul_sum] using h

/-- Finite-time overflow bound for uncapped shortest eligible lane.
    The terminal payoff is the indicator of excess above t (in token units). -/
theorem hall_batch_tail (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (edges : ω → Finset ι) (g : (ι → ℝ) → ω → ι) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hge : ∀ x o, g x o ∈ edges o) (hmin : ∀ (x : ι → ℝ) o i, i ∈ edges o → x (g x o) ≤ x i)
    (cuts : ∀ s : Finset ι, (∑ o, if edges o ⊆ s then w o else 0) ≤ c*s.card)
    (n : ℕ) (x : ι → ℝ) :
    t^2 * rollout w g c (fun y => if ∃ i, t ≤ y i then 1 else 0) n x ≤
      potential x + n*(1+Fintype.card ι*c^2) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [rollout, Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h
    · obtain ⟨i,hi⟩ := h
      have hsq := pow_le_pow_left₀ ht.le (hi.trans (le_max_right 0 _)) 2
      rw [mul_one]; exact hsq.trans (single_le_sum (fun j _ => sq_nonneg (max 0 (x j))) (mem_univ i))
    · simp only [mul_zero]; exact sum_nonneg (fun i _ => sq_nonneg _)
  | succ n ih =>
    have hscore := score_of_cuts w edges (g x) (fun i => max 0 (x i)) (fun _ => le_max_left _ _)
      (hge x) (fun o i hi => max_le_max_left _ (hmin x o i hi)) cuts
    have hd := drift_of_score w hw hw1 (g x) x hc hscore
    have h := sum_le_sum (s:= (univ : Finset ω)) (fun o _ => mul_le_mul_of_nonneg_left (ih (nextLoad x (g x o) c)) (hw o))
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul] at h
    simp only [rollout, mul_sum, Nat.cast_succ]
    simp_rw [mul_left_comm (t^2)] 
    linarith

end MoeStraggler
