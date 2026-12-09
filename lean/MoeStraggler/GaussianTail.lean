module
public import MoeStraggler.QuenchedMaximum

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable def normalTail (v : NNReal) (x : ℝ) := (gaussianReal 0 v).real (Ioi x)
noncomputable def extremeScale (n : ℕ) := Real.sqrt (2*Real.log n)

theorem normalTail_compl (v : NNReal) (x : ℝ) :
    normalTail v x = 1 - (gaussianReal 0 v).real (Iic x) := by
  rw [normalTail,←compl_Iic,measureReal_compl measurableSet_Iic]; simp [measureReal_def]

theorem normalTail_bounds {v : NNReal} (hv : 0<v) {x : ℝ} (hx : 0≤x) :
    gaussianPDFReal 0 v (x+1) ≤ normalTail v x ∧
    normalTail v x ≤ Real.exp (-x^2/(2*v)) := by
  have hv' : 0<(v:ℝ) := hv
  constructor
  · let s := Ioc x (x+1)
    have int : IntegrableOn (fun _ : ℝ => gaussianPDFReal 0 v (x+1)) s :=
      integrableOn_const (by dsimp [s]; simp [Real.volume_Ioc]) 
    have mono := setIntegral_mono_on int (integrable_gaussianPDFReal 0 v).integrableOn
      (show MeasurableSet s from measurableSet_Ioc) (fun y hy => by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [s] at hy
        have hxy : x < y := hy.1
        have hyx : y ≤ x+1 := hy.2
        simp only [sub_zero]
        nlinarith [sq_le_sq' (by linarith : -(x+1)≤y) hyx])
    have eqn : (gaussianReal 0 v).real s = ∫ y in s, gaussianPDFReal 0 v y := by
      rw [measureReal_def, gaussianReal_apply_eq_integral _ hv.ne',
        ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
    have one : volume.real s = 1 := by simp [s,Real.volume_real_Ioc_of_le (by linarith : x≤x+1)]
    rw [setIntegral_const,one,one_smul,←eqn] at mono
    exact mono.trans (measureReal_mono (fun y (hy : y ∈ s) => hy.1))
  · have h := measure_ge_le_exp_mul_mgf (X:=id) (μ:=gaussianReal 0 v) x
      (div_nonneg hx hv'.le) (integrable_exp_mul_gaussianReal (x/v))
    rw [mgf_id_gaussianReal,←Real.exp_add] at h
    have eqn : -(x/(v:ℝ))*x+(0*(x/v)+v*(x/v)^2/2) = -x^2/(2*v) := by field_simp; ring
    rw [eqn] at h
    exact (measureReal_mono (μ:=gaussianReal 0 v) (show Ioi x ⊆ {y | x ≤ id y} from fun _ hy => hy.le)).trans h

theorem scale_sq {n : ℕ} (hn : 1≤n) : extremeScale n ^ 2 = 2*Real.log n :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))

theorem extremeScale_atTop : Tendsto extremeScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ)<2))

private theorem logN_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Gaussian polynomial tails, uniformly in an arbitrary bounded nonnegative
    moving threshold c(n). The variance is kept explicit. -/
theorem normalTail_uniform {v : NNReal} (hv : 0<v) {K : ℝ} (_hK : 0≤K) :
    ∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in atTop, ∀ c ∈ Icc 0 K,
      |Real.log (normalTail v (c*extremeScale n))/Real.log n + c^2/v| < e := by
  let A := Real.log ((Real.sqrt (2*Real.pi*v))⁻¹)
  have hv' : 0<(v:ℝ) := hv
  have small : Tendsto (fun n : ℕ => (A-1/(2*v))/Real.log n - (2*K/v)/extremeScale n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a:=A-1/(2*v)) logN_top).sub
      (tendsto_const_nhds.div_atTop (a:=2*K/v) extremeScale_atTop)
  intro e he
  filter_upwards [small.eventually (lt_mem_nhds (by linarith : -e<0)),eventually_gt_atTop 1] with n hsmall hn
  intro c hc
  let L := Real.log n
  let b := extremeScale n
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hb : 0<b := Real.sqrt_pos.mpr (mul_pos (by norm_num) hL)
  have hb2 : b^2 = 2*L := scale_sq hn.le
  have bounds := normalTail_bounds hv (mul_nonneg hc.1 hb.le)
  have lo := Real.log_le_log (gaussianPDFReal_pos _ _ _ hv.ne') bounds.1
  have up := Real.log_le_log ((gaussianPDFReal_pos _ _ _ hv.ne').trans_le bounds.1) bounds.2
  rw [gaussianPDFReal,sub_zero,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at lo
  rw [Real.log_exp] at up
  change A + -((c*b+1)^2)/(2*v) ≤ Real.log (normalTail v (c*b)) at lo
  change Real.log (normalTail v (c*b)) ≤ -(c*b)^2/(2*v) at up
  change -e < (A-1/(2*v))/L - (2*K/v)/b at hsmall
  have eq1 : -(c*b)^2/(2*(v:ℝ))/L+c^2/v = 0 := by field_simp; nlinarith [congrArg (fun z : ℝ => c^2*z) hb2]
  have eq2 : (A+ -(c*b+1)^2/(2*(v:ℝ)))/L+c^2/v = (A-1/(2*v))/L-(2*c/v)/b := by
    field_simp
    linear_combination (norm := ring_nf) (-c^2*b-2*c)*(hb2)
  have mono := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc.2 (by norm_num : (0:ℝ)≤2)) hv'.le) hb.le
  change |Real.log (normalTail v (c*b))/L+c^2/v| < e
  rw [abs_lt]; constructor
  · linarith [div_le_div_of_nonneg_right lo hL.le]
  · linarith [div_le_div_of_nonneg_right up hL.le]

theorem normalTail_exponent {v : NNReal} (hv : 0<v) {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => Real.log (normalTail v (c*extremeScale n))/Real.log n)
      atTop (𝓝 (-c^2/v)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [normalTail_uniform hv hc e he] with n h
  simpa [Real.dist_eq,neg_div] using h c ⟨hc,le_rfl⟩

end MoeStraggler
