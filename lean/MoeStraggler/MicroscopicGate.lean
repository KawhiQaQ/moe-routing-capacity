module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def winnerSet (s : Finset ι) : Set (ι → ℝ) := {x | ∃ i ∈ s, ∀ j, x j ≤ x i}

private def belowBox (s : Finset ι) (h : ℝ) : Set (ι → ℝ) :=
  (s : Set ι).pi (fun _ => Set.Iic h)

omit [DecidableEq ι] [Nonempty ι] in
private theorem box_mass (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (h : ℝ) :
    (Measure.pi μ).real (belowBox s h) = ∏ i ∈ s, (μ i).real (Set.Iic h) := by
  simp [belowBox, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]

/-- Conditional-on-environment bounds for the actual argmax. They hold for
    arbitrary independent continuous scores, and even for the tie-inclusive
    winner event for atomic marginals. -/
theorem microscopic_bracket (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (lo hi : ℝ) :
    (∏ i ∈ sᶜ, (μ i).real (Set.Iic hi)) - (∏ i, (μ i).real (Set.Iic hi))
      ≤ (Measure.pi μ).real (winnerSet s) ∧
    (Measure.pi μ).real (winnerSet s) ≤
      1 - (∏ i ∈ s, (μ i).real (Set.Iic lo)) + ∏ i, (μ i).real (Set.Iic lo) := by
  classical
  let ν := Measure.pi μ
  have upper : winnerSet s ⊆ (belowBox s lo)ᶜ ∪ belowBox univ lo := by
    rintro x ⟨i,hi',hall⟩
    by_cases h : x ∈ belowBox s lo
    · exact Or.inr (fun j _ => (hall j).trans (h i hi'))
    · exact Or.inl h
  have lower : belowBox sᶜ hi ⊆ winnerSet s ∪ belowBox univ hi := by
    intro x hx
    obtain ⟨i,_,hm⟩ := exists_max_image univ x univ_nonempty
    by_cases h : i ∈ s
    · exact Or.inl ⟨i,h,fun j => hm j (mem_univ _)⟩
    · exact Or.inr (fun j _ => (hm j (mem_univ _)).trans (hx i (mem_compl.mpr h)))
  have measurable_box (t : ℝ) : MeasurableSet (belowBox s t) := by
    exact MeasurableSet.pi s.countable_toSet (fun _ _ => measurableSet_Iic)
  have hL := (measureReal_mono (μ:=ν) lower).trans (measureReal_union_le _ _)
  have hU := (measureReal_mono (μ:=ν) upper).trans (measureReal_union_le _ _)
  rw [measureReal_compl (measurable_box lo)] at hU
  dsimp only [ν] at hU hL
  simp only [box_mass] at hU hL
  have hone : (Measure.pi μ).real Set.univ = 1 := by simp [measureReal_def]
  rw [hone] at hU
  exact ⟨by linarith,hU⟩

/-- Independent Gaussian scores given a realized common context. -/
theorem gaussian_argmax_bracket (means : ι → ℝ) (variance : ι → NNReal)
    (s : Finset ι) (lo hi : ℝ) :
    let μ := fun i => gaussianReal (means i) (variance i)
    (∏ i ∈ sᶜ, (μ i).real (Set.Iic hi)) - (∏ i, (μ i).real (Set.Iic hi))
      ≤ (Measure.pi μ).real (winnerSet s) ∧
    (Measure.pi μ).real (winnerSet s) ≤
      1 - (∏ i ∈ s, (μ i).real (Set.Iic lo)) + ∏ i, (μ i).real (Set.Iic lo) :=
  microscopic_bracket _ s lo hi

end MoeStraggler
