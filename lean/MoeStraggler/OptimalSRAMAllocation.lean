module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset MeasureTheory ProbabilityTheory
variable {ι : Type*} [Fintype ι]

def stopLoss (D : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ) := ∑ i, max 0 (D i t-x i)

def quantileCap (D : ι → ℝ → ℝ) (b : ι → ℝ) (z : ℝ) (i : ι) := max (b i) (D i z)

/-- Common-quantile coupling gives optimal aggregate stop loss at *each* latent value. -/
theorem quantile_dominates (D : ι → ℝ → ℝ) (mono : ∀ i, Monotone (D i))
    (b y : ι → ℝ) (z t : ℝ) (hy : ∀ i, b i ≤ y i)
    (budget : ∑ i, y i = ∑ i, quantileCap D b z i) :
    stopLoss D (quantileCap D b z) t ≤ stopLoss D y t := by
  by_cases h : t ≤ z
  · apply sum_le_sum; intro i _
    have hh := (mono i h).trans (le_max_right (b i) (D i z))
    rw [max_eq_left (by dsimp [quantileCap]; linarith : D i t-quantileCap D b z i ≤ 0)]
    exact le_max_left _ _
  · have hh (i : ι) : max 0 (D i t-quantileCap D b z i) + quantileCap D b z i ≤
        max 0 (D i t-y i) + y i := by
      have hz := mono i (le_of_not_ge h)
      dsimp [quantileCap]
      have hi := hy i
      grind
    have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [sum_add_distrib, sum_add_distrib, budget] at hs
    unfold stopLoss; linarith

theorem strict_at_quantile (D : ι → ℝ → ℝ) (b y : ι → ℝ) (z : ℝ)
    (hy : ∀ i, b i ≤ y i) (budget : ∑ i, y i = ∑ i, quantileCap D b z i)
    (hne : y ≠ quantileCap D b z) :
    stopLoss D (quantileCap D b z) z < stopLoss D y z := by
  classical
  have ex : ∃ i, y i < quantileCap D b z i := by
    by_contra! h
    have h' : ∃ i, quantileCap D b z i < y i := by
      by_contra! h'; exact hne (funext (fun i => le_antisymm (h' i) (h i)))
    obtain ⟨j,hj⟩ := h'
    have := sum_lt_sum (s:=univ) (fun i _ => h i) ⟨j,mem_univ _,hj⟩
    linarith
  obtain ⟨j,hj⟩ := ex
  have zero' (i : ι) : max 0 (D i z-quantileCap D b z i) = 0 := by
    apply max_eq_left; dsimp [quantileCap]; linarith [le_max_right (b i) (D i z)]
  simp only [stopLoss, zero', sum_const_zero]
  apply sum_pos' (fun i _ => le_max_left _ _)
  refine ⟨j,mem_univ _,?_⟩
  have hb := hy j; dsimp [quantileCap] at hj; grind

noncomputable def logLoad (w σ : ι → ℝ) (i : ι) (t : ℝ) := w i * Real.exp (σ i*t-(σ i)^2/2)

private theorem loss_integrable (w σ x : ι → ℝ) :
    Integrable (stopLoss (logLoad w σ) x) (gaussianReal 0 1) := by
  apply integrable_finsetSum
  intro i _
  have he := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (σ i)
  have hw : Integrable (logLoad w σ i) (gaussianReal 0 1) := by
    change Integrable (fun t => w i * Real.exp (σ i*t-(σ i)^2/2)) _
    simpa [sub_eq_add_neg,Real.exp_add,mul_assoc,mul_comm,mul_left_comm] using
      (he.const_mul (w i * Real.exp (-((σ i)^2/2))))
  exact (integrable_const 0).sup (hw.sub (integrable_const _))

/-- Strict optimum for the actual Gaussian integral of lognormal overload.
    x denotes service capacity; identical replica throughput converts x to copies. -/
theorem lognormal_unique (w σ b y : ι → ℝ) (z : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ σ i) (hy : ∀ i, b i ≤ y i)
    (budget : ∑ i, y i = ∑ i, quantileCap (logLoad w σ) b z i)
    (hne : y ≠ quantileCap (logLoad w σ) b z) :
    (∫ t, stopLoss (logLoad w σ) (quantileCap (logLoad w σ) b z) t ∂gaussianReal 0 1) <
    ∫ t, stopLoss (logLoad w σ) y t ∂gaussianReal 0 1 := by
  let : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal) ≠ 0)).isOpenPosMeasure
  let D := logLoad w σ
  let x := quantileCap D b z
  have hm (i : ι) : Monotone (D i) := by
    intro u v huv; apply mul_le_mul_of_nonneg_left _ (hw i)
    apply Real.exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_left huv (hs i)]
  have cont (alloc : ι → ℝ) : Continuous (stopLoss D alloc) := by
    unfold stopLoss D logLoad; fun_prop
  have pos := integral_pos_of_integrable_nonneg_ne_zero (μ:=gaussianReal 0 1)
    (f:=fun t => stopLoss D y t - stopLoss D x t) (x:=z) ((cont y).sub (cont x))
    ((loss_integrable w σ y).sub (loss_integrable w σ x))
    (fun t => sub_nonneg.mpr (quantile_dominates D hm b y z t hy budget))
    (sub_pos.mpr (strict_at_quantile D b y z hy budget hne)).ne'
  rw [integral_sub (loss_integrable w σ y) (loss_integrable w σ x)] at pos
  exact sub_pos.mp pos

/-- For strictly positive scale parameters, every feasible finite service budget
    has a self-consistent common quantile, including the all-base endpoint. -/
theorem lognormal_budget_exists [Nonempty ι] (w σ b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ i, 0 < σ i) (hb : ∀ i, 0 < b i) (B : ℝ) (hB : ∑ i, b i ≤ B) :
    ∃ z : ℝ, (∑ i, quantileCap (logLoad w σ) b z i) = B := by
  classical
  let j := Classical.arbitrary ι
  have hBj : b j ≤ ∑ i, b i := single_le_sum (fun i _ => (hb i).le) (mem_univ j)
  have hBpos := (hb j).trans_le (hBj.trans hB)
  let inv := fun i v => (Real.log (v/w i)+(σ i)^2/2)/σ i
  have atInv (i : ι) {v : ℝ} (hv : 0 < v) : logLoad w σ i (inv i v) = v := by
    have h : σ i*inv i v-(σ i)^2/2 = Real.log (v/w i) := by dsimp [inv]; field_simp [(hs i).ne']; ring
    rw [logLoad,h,Real.exp_log (div_pos hv (hw i))]; field_simp [(hw i).ne']
  have mono (i : ι) : Monotone (logLoad w σ i) := by
    intro x y hxy; apply mul_le_mul_of_nonneg_left _ (hw i).le
    apply Real.exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_left hxy (hs i).le]
  let low := univ.inf' univ_nonempty (fun i => inv i (b i))
  let high := inv j B
  let f := fun z => ∑ i, quantileCap (logLoad w σ) b z i
  have cont : Continuous f := by dsimp [f,quantileCap,logLoad]; fun_prop
  have hlow : f low = ∑ i, b i := by
    apply sum_congr rfl; intro i _
    apply max_eq_left
    calc _ ≤ logLoad w σ i (inv i (b i)) := mono i (inf'_le _ (mem_univ i))
         _ = _ := atInv i (hb i)
  have hhigh : B ≤ f high := by
    calc B = logLoad w σ j high := (atInv j hBpos).symm
         _ ≤ quantileCap (logLoad w σ) b high j := le_max_right _ _
         _ ≤ _ := single_le_sum (f:=quantileCap (logLoad w σ) b high) (fun i _ => (hb i).le.trans (le_max_left _ _)) (mem_univ j)
  exact intermediate_value_univ low high cont ⟨hlow.trans_le hB,hhigh⟩

/-- The sign of the quantile is certified whenever the budget is strictly
    on one side of its value at zero, including clipped experts. -/
theorem lognormal_budget_regime (w σ b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ σ i) (z : ℝ) :
    let B := fun t => ∑ i, quantileCap (logLoad w σ) b t i
    (B 0 < B z → 0 < z) ∧ (B z < B 0 → z < 0) := by
  let B := fun t => ∑ i, quantileCap (logLoad w σ) b t i
  have hm : Monotone B := by
    intro x y h
    apply sum_le_sum; intro i _
    apply max_le_max_left
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left h (hs i)]
  exact ⟨fun h => lt_of_not_ge (fun hz => h.not_ge (hm hz)),
         fun h => lt_of_not_ge (fun hz => h.not_ge (hm hz))⟩

theorem sigma_peak (z s : ℝ) : z*s-s^2/2 ≤ z*z-z^2/2 := by nlinarith [sq_nonneg (s-z)]

theorem low_budget_shape {z s t : ℝ} (hz : z ≤ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    z*t-t^2/2 ≤ z*s-s^2/2 := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hst),
    mul_nonneg (sub_nonneg.mpr hst) (by linarith : 0 ≤ t+s)]

end MoeStraggler
