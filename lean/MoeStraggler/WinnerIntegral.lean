module
public import MoeStraggler.NormalizedGate

@[expose] public section
namespace MoeStraggler
open Finset MeasureTheory Set ProbabilityTheory Filter Topology

noncomputable def bandWinner {n : ℕ} (μ : Fin n → Measure ℝ) (D : Set ℝ) (i : Fin n) :=
  (Measure.pi μ).real {w | w i ∈ D ∧ ∀ j, w j≤w i}

/-- Finite-dimensional windowed argmax law. Competitors may have different marginals. -/
theorem band_winner_integral {n : ℕ} (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (D : Set ℝ) (hD : MeasurableSet D) (i : Fin n) :
    bandWinner μ D i = ∫ t in D, ∏ j ∈ univ.erase i, (μ j).real (Iic t) ∂μ i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    let Q := Measure.pi (fun j => μ (i.succAbove j))
    let S : Set (ℝ × (Fin n → ℝ)) := {v | v.1∈D ∧ ∀ j, v.2 j≤v.1}
    have hS : MeasurableSet S := by
      change MeasurableSet (Prod.fst ⁻¹' D ∩ {v : ℝ × (Fin n → ℝ) | ∀ j, v.2 j≤v.1})
      apply (hD.preimage measurable_fst).inter
      rw [show {v : ℝ × (Fin n → ℝ) | ∀ j, v.2 j≤v.1} = ⋂ j, {v | v.2 j≤v.1} by ext; simp]
      exact MeasurableSet.iInter fun j => measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_fst
    have pre : e ⁻¹' S={w | w i∈D ∧ ∀ j, w j≤w i} := by
      ext w; change (w i∈D ∧ ∀ j, w (i.succAbove j) ≤ w i) ↔ _
      simp [i.forall_iff_succAbove]
    have he := (measurePreserving_piFinSuccAbove μ i).map_eq
    have eqn (t : ℝ) : (Q (Prod.mk t ⁻¹' S)).toReal =
        D.indicator (fun t => ∏ j ∈ univ.erase i, (μ j).real (Iic t)) t := by
      by_cases h : t∈D
      · rw [Set.indicator_of_mem h]
        have eqn : Prod.mk t ⁻¹' S = Set.univ.pi (fun _ : Fin n => Iic t) := by ext; simp [S,h,Set.pi]
        rw [eqn,Measure.pi_pi,ENNReal.toReal_prod]
        have imageEq : (univ : Finset (Fin (n+1))).erase i = Finset.univ.image i.succAbove := by
          rw [Fin.image_succAbove_univ]; ext j; simp
        rw [imageEq,prod_image Fin.succAbove_right_injective.injOn]; rfl
      · have eqn : Prod.mk t ⁻¹' S = ∅ := by ext; simp [S,h]
        simp [eqn,h]
    unfold bandWinner; rw [←pre,measureReal_def,←Measure.map_apply e.measurable hS]
    change ((Measure.map (MeasurableEquiv.piFinSuccAbove _ i) (Measure.pi μ)) S).toReal = _
    rw [he,Measure.prod_apply hS,←integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Eventually.of_forall fun t => measure_lt_top _ _)]
    change (∫ t, (Q (Prod.mk t ⁻¹' S)).toReal ∂μ i)=_
    simp_rw [eqn]; rw [integral_indicator hD]

theorem band_winner_le {n : ℕ} (u : Fin n → ℝ) (v : Fin n → NNReal) (i : Fin n) (D : Set ℝ) :
    bandWinner (fun j => gaussianReal (u j) (v j)) D i ≤ heterogeneousWinner u v i := by
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw; exact ⟨i,mem_singleton_self _,hw.2⟩

/-- If the maximum falls in the window, one of the windowed winners occurs. -/
theorem band_winner_mass {n : ℕ} (hn : 0<n) (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {l h : ℝ} : 1-(∏ j, (μ j).real (Iic l))-(1-∏ j, (μ j).real (Iic h)) ≤
      ∑ i, bandWinner μ (Icc l h) i := by
  classical
  let P := Measure.pi μ
  let box := fun t : ℝ => Set.univ.pi (fun _ : Fin n => Iic t)
  let wins := fun i : Fin n => {w : Fin n → ℝ | w i∈Icc l h ∧ ∀ j, w j≤w i}
  have cover : (Set.univ : Set (Fin n → ℝ)) ⊆ (⋃ i, wins i) ∪ box l ∪ (box h)ᶜ := by
    intro w _; by_cases low : w∈box l
    · exact Or.inl (Or.inr low)
    by_cases high : w∈box h
    · obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin n)) w
        (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      have lmax : l≤w i := by
        by_contra! hlt; apply low; intro j _; exact (hi _ (mem_univ _)).trans hlt.le
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,⟨⟨lmax,high i (Set.mem_univ _)⟩,fun j => hi _ (mem_univ _)⟩⟩))
    · exact Or.inr high
  have H := measureReal_mono (μ:=P) cover
  have B := measureReal_union_le (μ:=P) ((⋃ i, wins i) ∪ box l) (box h)ᶜ
  have C := measureReal_union_le (μ:=P) (⋃ i, wins i) (box l)
  have W := measureReal_iUnion_fintype_le (μ:=P) wins
  have boxval (t : ℝ) : P.real (box t)=∏ j, (μ j).real (Iic t) := by
    simp only [P,box,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have compl := measureReal_add_measureReal_compl (μ:=P) (MeasurableSet.univ_pi (fun _ => measurableSet_Iic) :
    MeasurableSet (box h))
  have one : P.real Set.univ=1 := by simp [P,measureReal_def]
  change _ ≤ ∑ i, P.real (wins i)
  linarith [boxval l,boxval h]
end MoeStraggler
