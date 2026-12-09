module
public import MoeStraggler.GaussianCounts

@[expose] public section
namespace MoeStraggler
open Filter Topology Finset Set MeasureTheory ProbabilityTheory

/-- Strictly positive mean-one weights, with half the total demand on the first expert. -/
noncomputable def dominantWeights (n : ℕ) : Fin (n+2) → ℝ :=
  Fin.cons ((n+2:ℝ)/2) (fun _ => (n+2:ℝ)/(2*(n+1)))

theorem dominant_weights_valid (n : ℕ) : (∀ i, 0 < dominantWeights n i) ∧
    ∑ i, dominantWeights n i = (n+2:ℝ) := by
  constructor
  · intro i; induction i using Fin.cases <;> simp [dominantWeights] <;> positivity
  · rw [Fin.sum_univ_succ]; simp [dominantWeights]; field_simp; ring

/-- Even a single dominant expert rules out the unrestricted multiplicative lognormal
    crossover. A routed fraction is bounded by one at every realization.
    The normalized lognormal oracle with sigma=1 and w_0/E=1/2 exceeds 3/2
    on a fixed Gaussian event. No choice of logits or biases can repair this. -/
theorem dominant_weight_obstruction (p : ℕ → ℝ → ℝ) (hp : ∀ n z, p n z ≤ 1) :
    ¬ Tendsto (fun n => (gaussianReal 0 1).real {z | 1/2 ≤
      |p n z - dominantWeights n 0 / (n+2:ℝ) * Real.exp (z-1/2)|}) atTop (𝓝 0) := by
  intro H
  have lower (n : ℕ) : normalTail 1 3 ≤ (gaussianReal 0 1).real {z | 1/2 ≤
      |p n z - dominantWeights n 0 / (n+2:ℝ) * Real.exp (z-1/2)|} := by
    apply measureReal_mono (μ:=gaussianReal 0 1) _ (measure_ne_top _ _)
    intro z hz
    change 3<z at hz
    have eqn : dominantWeights n 0 / (n+2:ℝ) = 1/2 := by simp [dominantWeights]; field_simp
    change (1:ℝ)/2 ≤ |p n z - _|
    rw [eqn]
    have he := Real.add_one_le_exp (z-1/2)
    have hh := neg_le_abs (p n z - 1/2 * Real.exp (z-1/2))
    linarith [hp n z]
  exact (normalTail_pos (v:=1) (by norm_num) 3).not_ge (le_of_tendsto_of_tendsto'
    (tendsto_const_nhds (x:=normalTail 1 3)) H lower)
end MoeStraggler
