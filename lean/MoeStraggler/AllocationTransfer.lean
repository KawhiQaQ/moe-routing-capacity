module
public import MoeStraggler.CrossoverRisk
public import MoeStraggler.DiscreteStopLoss

@[expose] public section
namespace MoeStraggler
open Finset MeasureTheory ProbabilityTheory Filter Topology

/-- Capacities are measured as a fraction of the batch; multiplying by n returns
    the service units in the replica-allocation formula. -/
noncomputable def crossoverCap {n : ℕ} (ell σ base : Fin n → ℝ) (z : ℝ) :=
    quantileCap (logLoad (fun i => Real.exp (ell i)/n) σ) base z

noncomputable def gateRisk {n : ℕ} (ell σ cap : Fin n → ℝ) :=
    ∫ u, (∑ i, max 0 (weakGate ell σ u i-cap i)) ∂envLaw 1 n

private noncomputable def proxyRisk {n : ℕ} (ell σ cap : Fin n → ℝ) :=
    ∫ u, (∑ i, max 0 (Real.exp (ell i+σ i*u i-(σ i)^2/2)/n-cap i)) ∂envLaw 1 n

private theorem proxy_eq {n : ℕ} (ell σ cap : Fin n → ℝ) :
    proxyRisk ell σ cap=∫ t,stopLoss (logLoad (fun i => Real.exp (ell i)/n) σ) cap t ∂gaussianReal 0 1 := by
  let w := fun i => Real.exp (ell i)/n
  let F := fun i t => max 0 (logLoad w σ i t-cap i)
  have fi (i) : Integrable (F i) (gaussianReal 0 1) :=
    (integrable_const 0).sup (((logload_moments w σ i).1.integrable (by norm_num)).sub (integrable_const _))
  have e (i) (t : ℝ) : Real.exp (ell i+σ i*t-(σ i)^2/2)/n=logLoad w σ i t := by
    dsimp [logLoad,w]; rw [div_mul_eq_mul_div,←Real.exp_add]; congr 2; ring
  unfold proxyRisk; simp_rw [e]
  change (∫ u : Fin n → ℝ, (∑ i,F i (u i)) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
    ∫ t,(∑ i,F i t) ∂gaussianReal 0 1
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (i:=i) (fi i)),integral_finsetSum _ (fun i _ => fi i)]
  exact sum_congr rfl fun i _ => integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (fi i).aestronglyMeasurable

private theorem compare_risk (ell σ x y : (n : ℕ) → Fin n → ℝ) {K : ℝ}
    (hK : 0≤K) (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i,Real.exp (ell n i)=(n:ℝ))
    (cmp : ∀ n, proxyRisk (ell n) (σ n) (x n) ≤ proxyRisk (ell n) (σ n) (y n)) :
    Tendsto (fun n => max 0 (gateRisk (ell n) (σ n) (x n)-gateRisk (ell n) (σ n) (y n))) atTop (𝓝 0) := by
  let E := fun (c : (n : ℕ) → Fin n → ℝ) n => gateRisk (ell n) (σ n) (c n)-proxyRisk (ell n) (σ n) (c n)
  have lim (c : (n : ℕ) → Fin n → ℝ) : Tendsto (E c) atTop (𝓝 0) := gaussian_capacity_risk_transfer ell σ c hK hell hs cal
  have bound (n : ℕ) : max 0 (gateRisk (ell n) (σ n) (x n)-gateRisk (ell n) (σ n) (y n)) ≤ |E x n|+|E y n| := by
    apply max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have a := le_abs_self (E x n); have b := neg_le_abs (E y n); dsimp only [E] at a b ⊢; linarith [cmp n]
  exact squeeze_zero (fun _ => le_max_left _ _) bound (by simpa using (lim x).abs.add (lim y).abs)

/-- The limiting quantile allocation incurs vanishing positive regret on the
    true Gaussian-argmax objective against every feasible sequence of competitors. -/
theorem gaussian_quantile_regret (ell σ base y : (n : ℕ) → Fin n → ℝ) (z : ℕ → ℝ) {K : ℝ}
    (hK : 0≤K) (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i,Real.exp (ell n i)=(n:ℝ)) (sp : ∀ n i, 0≤σ n i)
    (feasible : ∀ n i, base n i≤y n i)
    (budget : ∀ n, ∑ i,y n i=∑ i,crossoverCap (ell n) (σ n) (base n) (z n) i) :
    Tendsto (fun n => max 0 (gateRisk (ell n) (σ n) (crossoverCap (ell n) (σ n) (base n) (z n))-
      gateRisk (ell n) (σ n) (y n))) atTop (𝓝 0) := by
  let x := fun n => crossoverCap (ell n) (σ n) (base n) (z n)
  apply compare_risk ell σ x y hK hell hs cal
  intro n
  by_cases h : y n=x n
  · rw [h]
  · rw [proxy_eq,proxy_eq]; exact (lognormal_unique _ _ _ _ (z n) (fun i => div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (sp n) (feasible n) (budget n) h).le

noncomputable def integerGateCap {n : ℕ} (b u : Fin n → ℝ) (x : Fin n → ℕ) (i : Fin n) :=
  b i+u i*x i

/-- Whole-copy marginal greedy on the lognormal approximation has vanishing excess
    expected drop on the actual Gaussian-argmax router against any equal-budget
    integer competitor, including size-dependent budgets and arbitrary greedy ties. -/
theorem gaussian_integer_regret (ell σ base u : (n : ℕ) → Fin n → ℝ)
    (R : ℕ → ℕ) (x y : (n : ℕ) → Fin n → ℕ) {K : ℝ}
    (hK : 0≤K) (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i,Real.exp (ell n i)=(n:ℝ)) (unit : ∀ n i,0 ≤ u n i)
    (greedy : ∀ n, MarginalRun (lossGain (discreteLoss (gaussianReal 0 1)
      (logLoad (fun i => Real.exp (ell n i)/n) (σ n)) (base n) (u n))) (R n) (x n))
    (budget : ∀ n,∑ i,y n i=R n) :
    Tendsto (fun n => max 0 (gateRisk (ell n) (σ n) (integerGateCap (base n) (u n) (x n))-
      gateRisk (ell n) (σ n) (integerGateCap (base n) (u n) (y n)))) atTop (𝓝 0) := by
  apply compare_risk ell σ _ _ hK hell hs cal
  intro n
  let D := logLoad (fun i => Real.exp (ell n i)/n) (σ n)
  have int (i) : Integrable (D i) (gaussianReal 0 1) := (logload_moments _ _ i).1.integrable (by norm_num)
  have eqn (v : Fin n → ℕ) : proxyRisk (ell n) (σ n) (integerGateCap (base n) (u n) v)=
      ∑ i,discreteLoss (gaussianReal 0 1) D (base n) (u n) i (v i) := by
    rw [proxy_eq]; unfold stopLoss
    exact integral_finsetSum _ (fun i _ => (integrable_const 0).sup ((int i).sub (integrable_const _)))
  rw [eqn,eqn]
  exact whole_copy_stoploss_optimal _ D int (base n) (u n) (unit n) (greedy n) (y n) (budget n)
end MoeStraggler
