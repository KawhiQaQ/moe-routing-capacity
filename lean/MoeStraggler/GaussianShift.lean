module
public import MoeStraggler.CrossoverRisk
public import MoeStraggler.GaussianPeak

@[expose] public section
namespace MoeStraggler
open Filter Topology Set Finset ProbabilityTheory MeasureTheory

def liftCoord {n : ℕ} (i : Fin n) (h : ℝ) (u : Fin n → ℝ) (j : Fin n) :=
  u j + if j=i then h else 0

theorem gaussian_lift_law {n : ℕ} (m : Fin n → ℝ) (v : NNReal) (i : Fin n) (h : ℝ) :
    (Measure.pi (fun j => gaussianReal (m j) v)).map (liftCoord i h) =
      Measure.pi (fun j => gaussianReal (liftCoord i h m j) v) := by
  unfold liftCoord; rw [Measure.pi_map_pi (f:=fun j t => t+if j=i then h else 0) (fun _ => by fun_prop)]
  simp only [gaussianReal_map_add_const]

theorem gaussian_lift_measurable {n : ℕ} (i : Fin n) (h : ℝ) : Measurable (liftCoord i h) := by
  apply measurable_pi_lambda; intro j; exact (measurable_pi_apply j).add_const _

private theorem pdf_ratio (m h x : ℝ) {v : NNReal} (hv : 0<v) :
    gaussianPDFReal (m+h) v x = gaussianPDFReal m v x*Real.exp ((h*(x-m)-h^2/2)/(v:ℝ)) := by
  unfold gaussianPDFReal; rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add]; congr 2
  field_simp [show (v:ℝ)≠0 from (show 0<(v:ℝ) from hv).ne']; ring

private theorem one_coord_compare {n : ℕ} (i : Fin n) (μ ν : Fin n → Measure ℝ)
    [∀ j,IsProbabilityMeasure (μ j)] [∀ j,IsProbabilityMeasure (ν j)] (other : ∀ j,j≠i → μ j=ν j)
    (s : Set (Fin n → ℝ)) (ms : MeasurableSet s) (D : Set ℝ) (hd : ∀ z∈s,z i∈D) (C : ℝ)
    (bound : ∀ T : Set ℝ, MeasurableSet T → T⊆D → (μ i).real T≤C*(ν i).real T) :
    (Measure.pi μ).real s ≤ C*(Measure.pi ν).real s := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    let A := e.symm ⁻¹' s
    let Q := Measure.pi (fun j => ν (i.succAbove j))
    have ma : MeasurableSet A := e.symm.measurable ms
    let T := fun w : Fin n → ℝ => (fun x => (x,w)) ⁻¹' A
    have mt (w) : MeasurableSet (T w) := ma.preimage (by fun_prop)
    have hT (w) : T w⊆D := by
      intro x hx; have H := hd (e.symm (x,w)) hx
      simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply] using H
    have fibers (γ : Fin (n+1) → Measure ℝ) [∀ j,IsProbabilityMeasure (γ j)]
        (eqn : ∀ j, γ (i.succAbove j)=ν (i.succAbove j)) :
        (Measure.pi γ).real s=∫ w,(γ i).real (T w) ∂Q := by
      have H := (measurePreserving_piFinSuccAbove γ i).map_eq
      have same : Measure.pi (fun j => γ (i.succAbove j))=Q := congrArg Measure.pi (funext eqn)
      rw [show s=e ⁻¹' A by ext; simp [A],measureReal_def,←Measure.map_apply e.measurable ma]
      change ((Measure.map (MeasurableEquiv.piFinSuccAbove _ i) (Measure.pi γ)) A).toReal=_
      rw [H,same,Measure.prod_apply_symm ma,←integral_toReal (measurable_measure_prodMk_right (μ:=γ i) ma).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _)]
      rfl
    have I (γ : Measure ℝ) [IsProbabilityMeasure γ] : Integrable (fun w => γ.real (T w)) Q :=
      (integrable_const (1:ℝ)).mono' ((measurable_measure_prodMk_right (μ:=γ) ma).ennreal_toReal.aestronglyMeasurable)
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [fibers μ (fun j => other _ (i.succAbove_ne j)),fibers ν (fun _ => rfl),←integral_const_mul]
    exact integral_mono (I _) ((I _).const_mul _) (fun w => bound (T w) (mt w) (hT w))

private theorem gaussian_density_compare (m l : ℝ) {v : NNReal} (hv : 0<v)
    (D : Set ℝ) (C : ℝ) (h : ∀ z∈D, gaussianPDFReal m v z ≤ C*gaussianPDFReal l v z)
    (s : Set ℝ) (ms : MeasurableSet s) (sub : s⊆D) :
    (gaussianReal m v).real s ≤ C*(gaussianReal l v).real s := by
  simp only [measureReal_def,gaussianReal_apply_eq_integral _ hv.ne',ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  rw [←integral_const_mul]; exact setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn ms (fun x hx => h x (sub hx))

/-- Comparison of two full product probabilities on a score-restricted event.
    Only one coordinate's Gaussian likelihood changes. -/
theorem lift_event_bound {n : ℕ} (i : Fin n) {v : NNReal} (hv : 0<v) (m : Fin n → ℝ)
    (h C : ℝ) (s : Set (Fin n → ℝ)) (ms : MeasurableSet s) (D : Set ℝ) (hd : ∀ z∈s,z i∈D)
    (rate : ∀ t∈D, (h*(t-m i)-h^2/2)/(v:ℝ)≤C) :
    (Measure.pi (fun j => gaussianReal (liftCoord i h m j) v)).real s ≤
      Real.exp C*(Measure.pi (fun j => gaussianReal (m j) v)).real s := by
  apply one_coord_compare i _ _ (fun j ne => by simp [liftCoord,ne]) s ms D hd
  apply gaussian_density_compare _ _ hv
  intro z hz; simp only [liftCoord,ite_true,pdf_ratio _ _ _ hv]
  rw [mul_comm (Real.exp C)]; apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
  exact Real.exp_le_exp.mpr (rate z hz)

end MoeStraggler
