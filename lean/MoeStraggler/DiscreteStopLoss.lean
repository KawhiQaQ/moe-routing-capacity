module
public import MoeStraggler.OptimalSRAMAllocation
public import MoeStraggler.MarginalAllocation

@[expose] public section
namespace MoeStraggler
open Finset MeasureTheory ProbabilityTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

noncomputable def discreteLoss (μ : Measure Ω) (D : ι → Ω → ℝ)
    (b u : ι → ℝ) (i : ι) (k : ℕ) : ℝ := ∫ t, max 0 (D i t - (b i+u i*k)) ∂μ

noncomputable def lossGain (L : ι → ℕ → ℝ) (i : ι) (k : ℕ) := L i k - L i (k+1)

omit [Fintype ι] [DecidableEq ι] in
/-- Diminishing marginal avoided overflow, under arbitrary integrable demand and
    expert-specific nonnegative service added by each integer copy. -/
theorem discrete_loss_diminishing (μ : Measure Ω) [IsFiniteMeasure μ] (D : ι → Ω → ℝ)
    (hD : ∀ i, Integrable (D i) μ) (b u : ι → ℝ) (hu : ∀ i, 0≤u i) (i : ι) :
    Antitone (lossGain (discreteLoss μ D b u) i) := by
  let F := fun (k : ℕ) (t : Ω) => max 0 (D i t - (b i+u i*k))
  have hi (k : ℕ) : Integrable (F k) μ := (integrable_const 0).sup ((hD i).sub (integrable_const _))
  have step (k : ℕ) (t : Ω) : F k t - F (k+1) t = min (u i) (F k t) := by
    dsimp [F]; push_cast
    by_cases h : 0≤D i t-(b i+u i*(k+1))
    · rw [max_eq_right h,max_eq_right (by nlinarith [hu i]),min_eq_left (by nlinarith [hu i])]; ring
    · rw [max_eq_left (le_of_not_ge h),sub_zero,min_eq_right (max_le (hu i) (by nlinarith))] 
  intro j k hj
  change (∫ t, F k t ∂μ)-(∫ t, F (k+1) t ∂μ) ≤ (∫ t, F j t ∂μ)-(∫ t, F (j+1) t ∂μ)
  rw [←integral_sub (hi k) (hi _),←integral_sub (hi j) (hi _)]
  apply integral_mono ((hi k).sub (hi _)) ((hi j).sub (hi _))
  intro t
  change F k t - F (k+1) t ≤ F j t - F (j+1) t
  rw [step,step]; apply min_le_min_left; apply max_le_max_left (0:ℝ)
  have hk : (j:ℝ)≤k := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_left hk (hu i)]

/-- The actual expected dropped mass is minimized by marginal-gain greedy for a
    whole-copy budget, including arbitrary ties. No independence of loads is required. -/
theorem whole_copy_stoploss_optimal (μ : Measure Ω) [IsFiniteMeasure μ] (D : ι → Ω → ℝ)
    (hD : ∀ i, Integrable (D i) μ) (b u : ι → ℝ) (hu : ∀ i, 0≤u i)
    {B : ℕ} {x : ι → ℕ} (run : MarginalRun (lossGain (discreteLoss μ D b u)) B x)
    (y : ι → ℕ) (hy : ∑ i, y i=B) :
    (∑ i, discreteLoss μ D b u i (x i)) ≤ ∑ i, discreteLoss μ D b u i (y i) := by
  let L := discreteLoss μ D b u
  have eqn (i : ι) (k : ℕ) : gainSum (lossGain L) i k = L i 0-L i k := by
    induction k with
    | zero => simp [gainSum]
    | succ k ih =>
      rw [gainSum,sum_range_succ]
      change gainSum (lossGain L) i k + (L i k-L i (k+1)) = _
      rw [ih]; ring
  have h := integer_greedy_optimal (discrete_loss_diminishing μ D hD b u hu) run y hy
  change (∑ i, gainSum (lossGain L) i (y i)) ≤ ∑ i, gainSum (lossGain L) i (x i) at h
  simp only [eqn,sum_sub_distrib] at h
  change (∑ i, L i (x i)) ≤ ∑ i, L i (y i); linarith

end MoeStraggler
