module
public import MoeStraggler.GaussianTail

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset
noncomputable def stdPDF := gaussianPDFReal 0 1
noncomputable def edgeCenter (A : ℝ) (n : ℕ) := Real.sqrt (extremeScale n^2-2*Real.log (A*extremeScale n))

theorem edge_pdf_shift (t u : ℝ) :
    stdPDF (t+u) = stdPDF t*Real.exp (-t*u-u^2/2) := by
  simp only [stdPDF,gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,mul_assoc,←Real.exp_add]
  congr 2; ring

theorem std_measure (s : Set ℝ) :
    (gaussianReal 0 1).real s=∫ z in s, stdPDF z := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal)≠0),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  rfl

/-- A finite tail bound using the tangent to the Gaussian log density. -/
theorem mills_upper {t : ℝ} (ht : 0<t) : normalTail 1 t ≤ stdPDF t/t := by
  let c := stdPDF t*Real.exp (t*t)
  have h (z : ℝ) : stdPDF z ≤ c*Real.exp (-t*z) := by
    rw [show z=t+(z-t) by ring,edge_pdf_shift]
    dsimp [c]; rw [mul_assoc,←Real.exp_add]; apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (z-t)]
  rw [normalTail,std_measure]
  have H := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) t).const_mul c) measurableSet_Ioi (fun z _ => h z)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)] at H
  exact H.trans_eq (by dsimp [c]; rw [neg_div_neg_eq,←mul_div_assoc, mul_assoc,←Real.exp_add]; ring_nf; simp)

/-- The lower bound only needs a density interval of width 1/L. -/
theorem edge_band_lower {t L : ℝ} (ht : 0≤t) (hL : 1≤L) (htL : t≤L) :
    stdPDF t*Real.exp (-2)/L ≤ (gaussianReal 0 1).real (Ioc t (t+1/L)) := by
  have pos : 0<L := by linarith
  let I := Ioc t (t+1/L)
  have c (z : ℝ) (hz : z∈I) : stdPDF t*Real.exp (-2) ≤ stdPDF z := by
    rw [show z=t+(z-t) by ring,edge_pdf_shift]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..); apply Real.exp_le_exp.mpr
    have lo : 0≤z-t := sub_nonneg.mpr hz.1.le
    have hi : z-t≤1/L := by linarith [hz.2]
    have small : z-t≤1 := hi.trans ((one_div_le_one_div_of_le zero_lt_one hL).trans_eq (by norm_num))
    have ts : t*(z-t)≤1 := (mul_le_mul_of_nonneg_right htL lo).trans (by
      have H := (le_div_iff₀ pos).mp hi; linarith)
    nlinarith [mul_nonneg lo (sub_nonneg.mpr small)]
  have finite : volume I ≠ ⊤ := by dsimp [I]; simp
  have H := setIntegral_mono_on (integrableOn_const (s:=I) finite) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc c
  rw [setIntegral_const,show volume.real I=1/L by
    dsimp [I]; rw [Real.volume_real_Ioc_of_le (by linarith [one_div_pos.mpr pos])]; ring,smul_eq_mul] at H
  change 1/L*(stdPDF t*Real.exp (-2)) ≤ ∫ z in I, stdPDF z at H
  rw [←std_measure] at H
  apply le_trans _ H
  dsimp [stdPDF]; ring_nf; rfl

theorem edge_tail_lower {t L : ℝ} (ht : 0≤t) (hL : 1≤L) (htL : t≤L) :
    stdPDF t*Real.exp (-2)/L ≤ normalTail 1 t :=
  (edge_band_lower ht hL htL).trans (measureReal_mono (μ:=gaussianReal 0 1)
    (show Ioc t (t+1/L)⊆Ioi t from fun _ h => h.1))

/-- The low-score contribution of a tilted REM partition, normalized at a deterministic
    edge level. Exact in finite dimension up to the removed negative quadratic. -/
theorem edge_low_integral {t L β u : ℝ} (hL : 0<L) (ht : t≤L) (hβ : 1<β) (hu : 0≤u) :
    (∫ z in Iic (t-u/L), Real.exp (β*L*(z-t)) ∂gaussianReal 0 1) ≤
      stdPDF t / ((β-1)*L) * Real.exp (-(β-1)*u) := by
  let a := (β-1)*L
  have ha : 0<a := mul_pos (sub_pos.mpr hβ) hL
  let c := stdPDF t*Real.exp (-a*t)
  let v := t-u/L
  have dom (z : ℝ) (hz : z∈Iic v) :
      Real.exp (β*L*(z-t))*stdPDF z ≤ c*Real.exp (a*z) := by
    have hv : z≤t := (show z≤t-u/L from hz).trans (sub_le_self _ (div_nonneg hu hL.le))
    rw [show stdPDF z = stdPDF t*Real.exp (-t*(z-t)-(z-t)^2/2) by convert edge_pdf_shift t (z-t) using 2 <;> ring]
    dsimp [c]; rw [mul_left_comm,mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..); apply Real.exp_le_exp.mpr
    dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv),sq_nonneg (z-t)]
  have rep : (∫ z in Iic v, Real.exp (β*L*(z-t)) ∂gaussianReal 0 1)=
      ∫ z in Iic v, Real.exp (β*L*(z-t))*stdPDF z := by
    rw [←integral_indicator measurableSet_Iic,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),
      ←integral_indicator measurableSet_Iic]
    apply integral_congr_ae; filter_upwards with z
    by_cases h : z∈Iic v <;> simp [h,stdPDF,smul_eq_mul,mul_comm]
  rw [rep]
  have hi := (integrableOn_exp_mul_Iic ha v).const_mul c
  have fg : IntegrableOn (fun z => Real.exp (β*L*(z-t))*stdPDF z) (Iic v) := by
    apply hi.mono' (by unfold stdPDF gaussianPDFReal; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (show 0 ≤ stdPDF z from gaussianPDFReal_nonneg ..))]
    exact dom z hz
  have H := setIntegral_mono_on fg hi measurableSet_Iic dom
  rw [integral_const_mul,integral_exp_mul_Iic ha] at H
  apply H.trans_eq
  dsimp only [c,v]; rw [←mul_div_assoc, mul_assoc,←Real.exp_add,
    show -a*t+a*(t-u/L)=-(β-1)*u by dsimp [a]; field_simp; ring]
  ring

theorem edge_center_scale {A : ℝ} (hA : 0<A) :
    ∀ᶠ n : ℕ in atTop, let L := extremeScale n; let t := edgeCenter A n
      1≤L ∧ 3*L/4≤t ∧ t≤L ∧ (n:ℝ)*stdPDF t/L=A/Real.sqrt (2*Real.pi) := by
  filter_upwards [extremeScale_atTop.eventually_gt_atTop (max (1/A) (max (8*A+1) 1)),
    eventually_gt_atTop 1] with n h hn
  let L := extremeScale n
  have big : max (1/A) (max (8*A+1) 1)<L := h
  have L1 : 1<L := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt big)
  have L0 := zero_lt_one.trans L1
  have u : 1≤A*L := by have := (div_lt_iff₀ hA).mp ((le_max_left _ _).trans_lt big); linarith
  have hlog := Real.log_nonneg u
  have hi := Real.log_le_sub_one_of_pos (mul_pos hA L0)
  have sq : 0≤L^2-2*Real.log (A*L) := by
    have HH := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt big)
    nlinarith [mul_nonneg (sub_nonneg.mpr HH.le) L0.le]
  have eqn : (edgeCenter A n)^2=L^2-2*Real.log (A*L) := Real.sq_sqrt sq
  have lo : 3*L/4≤edgeCenter A n := by
    have HH := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt big)
    nlinarith [mul_nonneg (sub_nonneg.mpr HH.le) L0.le,Real.sqrt_nonneg (L^2-2*Real.log (A*L)),
      mul_nonneg (show 0≤edgeCenter A n from Real.sqrt_nonneg _) L0.le]
  have up : edgeCenter A n≤L := by nlinarith [sq_nonneg (edgeCenter A n-L)]
  refine ⟨L1.le,lo,up,?_⟩
  have exponent : -(edgeCenter A n)^2/2= -Real.log n+Real.log (A*L) := by rw [eqn,show L^2=_ from scale_sq hn.le]; ring
  dsimp only [stdPDF,gaussianPDFReal]; simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [exponent,Real.exp_add,Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hn)),Real.exp_log (mul_pos hA L0)]
  change (n:ℝ)*(_*((n:ℝ)⁻¹*(A*L)))/L=_
  field_simp [L0.ne']
end MoeStraggler
