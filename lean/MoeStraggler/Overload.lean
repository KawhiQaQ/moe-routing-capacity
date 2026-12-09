module
public import MoeStraggler.IntegerPhase
public import MoeStraggler.ProbabilisticBounds

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- A convex quadratic lies below the chord connecting two feasible endpoints. -/
private theorem chord {a b L H k A C : ℝ} (hb : 0 ≤ b) (hk : L ≤ k) (hk' : k ≤ H)
    (hL : quadDemand a b L ≤ A*L+C) (hH : quadDemand a b H ≤ A*H+C) :
    quadDemand a b k ≤ A*k+C := by
  rcases eq_or_lt_of_le (hk.trans hk') with eq | pos
  · have : k=L := by linarith
    simpa [this] using hL
  let f := fun x => A*x+C-quadDemand a b x
  have h : (H-L)*f k = (H-k)*f L+(k-L)*f H+b*(H-L)*(H-k)*(k-L) := by dsimp [f,quadDemand]; ring
  have hh : 0 ≤ (H-L)*f k := by
    rw [h]; exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hL))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hH)))
      (mul_nonneg (mul_nonneg (mul_nonneg hb (by linarith)) (by linarith)) (by linarith))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

/-- Exact Hall deficiency after optimizing whole replicas.
    The minimum slack is the maximum of the empty, light-group and entire-group deficits. -/
theorem integer_drop_iff (v : Finset ι) (l u m : ℕ) (hv : v.card = l+u) (hm : 1 ≤ m)
    {a b c D : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ n : ι → ℕ, (∀ i ∈ v, 1 ≤ n i) ∧ (∑ i ∈ v, n i) ≤ m*v.card+u ∧
      ∀ s ⊆ v, quadDemand a b s.card ≤ c*(∑ i ∈ s, (n i:ℝ))+D) ↔
    0 ≤ D ∧ quadDemand a b l ≤ c*(m*l)+D ∧ quadDemand a b v.card ≤ c*(m*v.card+u)+D := by
  classical
  constructor
  · rintro ⟨n,_,budget,cuts⟩
    obtain ⟨s,hs,he,hn⟩ := light_cut v n l u m hv budget
    have hsmall := cuts s hs; rw [he] at hsmall
    have h₁ : (∑ i ∈ s, (n i:ℝ)) ≤ (m:ℝ)*l := by exact_mod_cast hn
    have h₂ : (∑ i ∈ v, (n i:ℝ)) ≤ (m:ℝ)*v.card+u := by exact_mod_cast budget
    refine ⟨by simpa [quadDemand] using cuts ∅ (empty_subset _), ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left h₁ hc]
    · linarith [mul_le_mul_of_nonneg_left h₂ hc, cuts v (Subset.rfl)]
  · rintro ⟨hD,hL,hH⟩
    obtain ⟨t, ht, hn⟩ := exists_subset_card_eq (s:=v) (show u ≤ v.card by omega)
    let n := fun i => m + (if i ∈ t then 1 else 0)
    have count (s : Finset ι) : ∑ i ∈ s, n i = m*s.card+(s∩t).card := by simp [n,sum_add_distrib,Nat.mul_comm]
    refine ⟨n,fun i _ => by dsimp [n]; omega,by rw [count,inter_eq_right.mpr ht,hn],?_⟩
    intro s hs
    have count' : (∑ i ∈ s, (n i:ℝ)) = m*(s.card:ℝ)+(s∩t).card := by exact_mod_cast count s
    rw [count']
    have hv' : (v.card:ℝ) = l+u := by exact_mod_cast hv
    have hk : (s.card:ℝ) ≤ v.card := by exact_mod_cast card_le_card hs
    by_cases hl : (s.card:ℝ) ≤ l
    · have h := chord (a:=a) hb (by positivity : 0 ≤ (s.card:ℝ)) hl
        (show quadDemand a b 0 ≤ (c*m)*0+D by simpa [quadDemand] using hD)
        (show quadDemand a b l ≤ (c*m)*l+D by linarith)
      nlinarith [mul_nonneg hc (show (0:ℝ) ≤ (s∩t).card by positivity)]
    · have cL : quadDemand a b l ≤ (c*(m+1))*l+(D-c*l) := by nlinarith
      have cH : quadDemand a b v.card ≤ (c*(m+1))*v.card+(D-c*l) := by
        have := congrArg (fun x : ℝ => c*x) hv'; nlinarith
      have h := chord hb (le_of_not_ge hl) hk cL cH
      have hu := card_le_card (union_subset hs ht)
      have hi := card_union_add_card_inter s t
      have hbound : (s.card:ℝ) ≤ (s∩t).card + l := by exact_mod_cast (show s.card ≤ (s∩t).card+l by omega)
      nlinarith [mul_le_mul_of_nonneg_left hbound hc]

/-- Integer multiplicities and an exact drop allowance on a realized batch. -/
theorem drop_slots_iff {J V : Type*} [Fintype J] [DecidableEq V] (e : J → Finset V) (d : ℕ) :
    (∀ s : Finset V, (univ.filter (fun j => e j ⊆ s)).card ≤ s.card+d) ↔
    ∃ f : J → V ⊕ Fin d, Function.Injective f ∧ ∀ j, f j ∈ (e j).disjSum univ := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  have union_eq (js : Finset J) (h : js.Nonempty) :
      js.biUnion (fun j => (e j).disjSum (univ : Finset (Fin d))) =
        (js.biUnion e).disjSum univ := by
    ext x; cases x with
    | inl x => simp
    | inr x => simpa using (show ∃ j, j ∈ js from h)
  constructor
  · intro H js
    by_cases hj : js.Nonempty
    · rw [union_eq js hj, card_disjSum]; simp only [card_univ, Fintype.card_fin]
      apply le_trans _ (H (js.biUnion e)); apply card_le_card
      intro j h; exact mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem e h⟩
    · simp [not_nonempty_iff_eq_empty.mp hj]
  · intro H s
    let js := univ.filter (fun j => e j ⊆ s)
    by_cases hj : js.Nonempty
    · have h := H js
      rw [union_eq js hj, card_disjSum, card_univ, Fintype.card_fin] at h
      have hs : js.biUnion e ⊆ s := by
        intro i hi; obtain ⟨j,hj',hi'⟩ := mem_biUnion.mp hi; exact (mem_filter.mp hj').2 hi'
      exact h.trans (Nat.add_le_add_right (card_le_card hs) _)
    · change js.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hj]

end MoeStraggler
