module
public import MoeStraggler.WinnerIntegral

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

noncomputable def weakVariance (L s : ℝ) : NNReal := (1-s^2/L^2).toNNReal

/-- Density relative to the standard normal evaluated at t*L. Here x is log(w)+sigma*U. -/
noncomputable def relativePDF (L t x s : ℝ) :=
  gaussianPDFReal (x/L) (weakVariance L s) (t*L) / gaussianPDFReal 0 1 (t*L)

private noncomputable def regularRatio (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let h := y.1.1
  let t := y.1.2
  let x := y.2.1
  let s := y.2.2
  let v := max (1/2:ℝ) (1-s^2*h)
  Real.exp ((2*t*x-s^2*t^2-h*x^2)/(2*v))/Real.sqrt v

private theorem ratio_identity {L t x s : ℝ} (hL : 0<L) (hv : 1/2 ≤ 1-s^2/L^2) :
    relativePDF L t x s = regularRatio ((1/L^2,t),(x,s)) := by
  let V := 1-s^2/L^2
  have hV : 0<V := by dsimp [V]; linarith
  have v : (weakVariance L s:ℝ)=V := Real.coe_toNNReal _ hV.le
  have sqr : Real.sqrt (2*Real.pi*V) = Real.sqrt (2*Real.pi)*Real.sqrt V :=
    Real.sqrt_mul (by positivity) _
  have base : 0<Real.sqrt (2*Real.pi) := by positivity
  have expo : -(t*L-x/L)^2/(2*V) - (-(t*L)^2/2) =
      (2*t*x-s^2*t^2-(1/L^2)*x^2)/(2*V) := by
    dsimp [V]; field_simp [hL.ne',show L^2-s^2 ≠ 0 by
      have hh := (div_lt_one (sq_pos_of_pos hL)).mp (show s^2/L^2<1 by linarith)
      linarith]; ring
  unfold relativePDF regularRatio
  simp only [gaussianPDFReal,v,NNReal.coe_one,mul_one,sub_zero]
  rw [sqr,show s^2*(1/L^2)=s^2/L^2 by ring,max_eq_right hv]
  change _ = Real.exp ((2*t*x-s^2*t^2-1/L^2*x^2)/(2*V))/Real.sqrt V
  rw [←expo,Real.exp_sub]; field_simp [(Real.sqrt_pos.mpr hV).ne',base.ne']

private theorem ratio_cont : Continuous regularRatio := by
  have H (y : (ℝ × ℝ) × (ℝ × ℝ)) : 0 < max (1/2:ℝ) (1-y.2.2^2*y.1.1) :=
    (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  let V := fun y : (ℝ × ℝ) × (ℝ × ℝ) => max (1/2:ℝ) (1-y.2.2^2*y.1.1)
  change Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
    Real.exp ((2*y.1.2*y.2.1-y.2.2^2*y.1.2^2-y.1.1*y.2.1^2)/(2*V y))/Real.sqrt (V y))
  have cont : Continuous V := by dsimp [V]; fun_prop
  exact (Real.continuous_exp.comp (Continuous.div (by fun_prop) (continuous_const.mul cont)
    (fun y => mul_ne_zero (by norm_num) (H y).ne'))).div (Real.continuous_sqrt.comp cont) (fun y => (Real.sqrt_pos.mpr (H y)).ne')

private theorem regular_zero (x s : ℝ) : regularRatio ((0,1),(x,s)) = Real.exp (x-s^2/2) := by
  dsimp [regularRatio]; norm_num; congr 1; ring

/-- Uniform local limit for actual Gaussian likelihood ratios, simultaneously over
    compact sets of signal shifts and scales and scores close to the extreme level. -/
theorem weak_pdf_local {K ε : ℝ} (hK : 0≤K) (he : 0<ε) :
    ∃ δ>0, δ≤1/2 ∧ ∀ᶠ L : ℝ in atTop, ∀ t x s : ℝ, |t-1|≤δ → |x|≤K → |s|≤K →
      |relativePDF L t x s-Real.exp (x-s^2/2)|≤ε := by
  let D := Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) (K+2)
  have uni := (isCompact_closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) (K+2)).uniformContinuousOn_of_continuous
    ratio_cont.continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff_le.mp uni ε he
  let r := min (1/2:ℝ) δ
  have hr : 0<r := lt_min (by norm_num) hδ
  refine ⟨r,hr,min_le_left _ _,?_⟩
  have decay : Tendsto (fun L : ℝ => 1/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  filter_upwards [decay.eventually (gt_mem_nhds hr),eventually_gt_atTop (2*K+1)] with L hi hlarge
  intro t x s ht hx hs
  have hL : 0<L := by linarith
  have v : 1/2≤1-s^2/L^2 := by
    have habs := abs_le.mp hs
    have hh : s^2≤K^2 := sq_le_sq' habs.1 habs.2
    have hh' : (2*K+1)^2≤L^2 := pow_le_pow_left₀ (by linarith) hlarge.le 2
    have := (div_le_iff₀ (sq_pos_of_pos hL)).mpr (show s^2≤(1/2)*L^2 by nlinarith [sq_nonneg K])
    linarith
  have hr' : r≤1/2 := min_le_left _ _
  have hs0 : 0≤1/L^2 := by positivity
  have ball (h' t' : ℝ) (hh : |h'|≤r) (ht' : |t'-1|≤r) : ((h',t'),(x,s)) ∈ D := by
    change dist ((h',t'),(x,s)) 0 ≤ K+2
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_le_iff]
    refine ⟨⟨by linarith,abs_le.mpr ⟨?_,?_⟩⟩,⟨by linarith,by linarith⟩⟩ <;> linarith [(abs_le.mp ht').1,(abs_le.mp ht').2]
  have a := ball (1/L^2) t (by rw [abs_of_nonneg hs0]; exact hi.le) ht
  have b := ball 0 1 (by simpa using hr.le) (by simpa using hr.le)
  have close : dist (((1/L^2,t),(x,s)) : (ℝ × ℝ) × (ℝ × ℝ)) ((0,1),(x,s))≤δ := by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hs0,max_le_iff]
    exact ⟨⟨hi.le.trans (min_le_right _ _),ht.trans (min_le_right _ _)⟩,hδ.le⟩
  have bound := H _ a _ b close
  rw [ratio_identity hL v,←regular_zero x s]; exact bound

/-- Uniform integrable envelope; only the local-limit estimate requires bounded x. -/
theorem weak_pdf_envelope {L t x s : ℝ} (hL : 0<L) (hv : 1/2 ≤ 1-s^2/L^2) (ht : |t|≤2) :
    relativePDF L t x s ≤ 2*Real.exp (4*|x|) := by
  rw [ratio_identity hL hv]; dsimp only [regularRatio]
  rw [show s^2*(1/L^2)=s^2/L^2 by ring,max_eq_right hv]
  let V := 1-s^2/L^2
  have v : 1/2≤V := hv
  have sV : 1/2≤Real.sqrt V := by nlinarith [Real.sq_sqrt (show 0≤V by linarith),Real.sqrt_nonneg V]
  have tx : t*x ≤ 2*|x| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  have e : (2*t*x-s^2*t^2-(1/L^2)*x^2)/(2*V)≤4*|x| := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t),mul_nonneg (show 0≤1/L^2 by positivity) (sq_nonneg x),
      mul_nonneg (abs_nonneg x) (sub_nonneg.mpr v)]
  apply (div_le_iff₀ (show 0<Real.sqrt V by linarith)).mpr
  exact (Real.exp_le_exp.mpr e).trans (by nlinarith [mul_nonneg (Real.exp_pos (4*|x|)).le (sub_nonneg.mpr sV)])
end MoeStraggler
