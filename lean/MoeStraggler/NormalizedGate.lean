module
public import MoeStraggler.WinnerRate

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Finset Set Filter Topology

noncomputable def heterogeneousWinner {n : ℕ} (u : Fin n → ℝ) (v : Fin n → NNReal) (i : Fin n) :=
  (Measure.pi (fun j => gaussianReal (u j) (v j))).real (winnerSet {i})

theorem heterogeneous_winner_total {n : ℕ} (hn : 0<n) (u : Fin n → ℝ) (v : Fin n → NNReal)
    (hv : ∀ i, 0<v i) : ∑ i, heterogeneousWinner u v i = 1 := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μ := fun i : Fin n => gaussianReal (u i) (v i)
  let P := Measure.pi μ
  let X := fun i (w : Fin n → ℝ) => w i
  have law (i : Fin n) : HasLaw (X i) (μ i) P := (measurePreserving_eval μ i).hasLaw
  have ind : iIndepFun X P := iIndepFun_pi (X:=fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have inject : ∀ᵐ w ∂P, Function.Injective w := by
    have pair (i j : Fin n) : ∀ᵐ w ∂P, i ≠ j → w i ≠ w j := by
      by_cases hij : i=j
      · simp [hij]
      have diff := gaussianReal_add_gaussianReal_of_indepFun (ind.indepFun hij).neg_right
        (law i) (gaussianReal_neg (law j))
      have : NullSingletonClass (gaussianReal (u i + -u j) (v i+v j)) :=
        nullSingletonClass_gaussianReal (add_pos (hv i) (hv j)).ne'
      have zero : P ((X i + -X j) ⁻¹' {(0:ℝ)}) = 0 := by
        rw [←Measure.map_apply (show Measurable (X i + -X j) by dsimp [X]; fun_prop) (measurableSet_singleton 0),diff]
        exact measure_singleton 0
      apply ae_iff.mpr
      apply measure_mono_null _ zero
      intro w hw; change ¬ (i ≠ j → w i ≠ w j) at hw
      push Not at hw
      change w i + -w j = 0
      rw [hw.2]; ring
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (pair i))] with w hw
    intro i j h; by_contra hn'; exact hw i j hn' h
  let S := fun i : Fin n => winnerSet ({i} : Finset (Fin n))
  have event (w : Fin n → ℝ) (i : Fin n) : w ∈ S i ↔ ∀ j, w j≤w i := by simp [S,winnerSet]
  have meas (i : Fin n) : MeasurableSet (S i) := by
    rw [show S i = ⋂ j, {w : Fin n → ℝ | w j ≤ w i} by ext w; simp [event]]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  let f := fun i => (S i).indicator (fun _ => (1:ℝ))
  have repr (i : Fin n) : heterogeneousWinner u v i = ∫ w, f i w ∂P := (integral_indicator_one (meas i)).symm
  simp_rw [repr]
  rw [←integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (meas i))]
  have almost : (fun w => ∑ i, f i w) =ᵐ[P] fun _ => 1 := by
    filter_upwards [inject] with w hw
    obtain ⟨i,_,hmax⟩ := exists_max_image univ w univ_nonempty
    rw [sum_eq_single i]
    · exact Set.indicator_of_mem ((event w i).mpr (fun j => hmax j (mem_univ _))) _
    · intro j _ hji; apply Set.indicator_of_notMem
      intro h; apply hji; exact hw (le_antisymm (hmax j (mem_univ _)) ((event _ _).mp h i))
    · simp
  rw [integral_congr_ae almost]; simp [P]

theorem gaussian_winner_total {n : ℕ} (hn : 0<n) {b : NNReal} (hb : 0<b) (u : Fin n → ℝ) :
    ∑ i, conditionalWinner b u i = 1 := by
  exact heterogeneous_winner_total hn u (fun _ => b) (fun _ => hb)

end MoeStraggler
