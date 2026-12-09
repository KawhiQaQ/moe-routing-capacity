module
public import MoeStraggler.GlassPoint
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

noncomputable def truncEdge (A : ℝ) (n : ℕ) := edgeCenter (A*Real.sqrt (2*Real.pi)) n
noncomputable def truncLaw (t : ℝ) := cond (gaussianReal 0 1) (Iic t)
noncomputable def edgeDepth (n : ℕ) (t x : ℝ) := extremeScale n*(t-x)/3

private theorem trunc_parameters {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, let L := extremeScale n; let t := truncEdge A n
      1 ≤ L ∧ 3*L/4 ≤ t ∧ t ≤ L ∧ L-t ≤ 2*(A*Real.sqrt (2*Real.pi)) ∧
      (n:ℝ)*stdPDF t=A*L ∧ (n:ℝ)*normalTail 1 t ≤ 2*A := by
  let c := Real.sqrt (2*Real.pi)
  have cp : 0 < c := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  filter_upwards [edge_center_scale (mul_pos hA cp),edge_distance (mul_pos hA cp)] with n H dist
  let L := extremeScale n
  let t := truncEdge A n
  have lp : 0 < L := zero_lt_one.trans_le H.1
  have lo : 3*L/4 ≤ t := H.2.1
  have tp : 0 < t := by linarith
  have id : (n:ℝ)*stdPDF t=A*L := by
    have eqn : (n:ℝ)*stdPDF t/L=A*c/c := H.2.2.2
    rw [mul_div_cancel_right₀ _ cp.ne'] at eqn
    exact (div_eq_iff lp.ne').mp eqn
  refine ⟨H.1,lo,H.2.2.1,dist,id,?_⟩
  apply (mul_le_mul_of_nonneg_left (mills_upper tp) (Nat.cast_nonneg n)).trans
  rw [←mul_div_assoc,id,div_le_iff₀ tp]; nlinarith [mul_nonneg hA.le (show 0 ≤ 2*t-L by linarith)]

/-- Conditioning each coordinate to lie below the same edge costs a constant
    probability, uniformly in the number of coordinates. -/
theorem trunc_edge_cost {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, let t := truncEdge A n; let F := (gaussianReal 0 1).real (Iic t)
      0 < F ∧ Real.exp (-(4*A)) ≤ F^n := by
  filter_upwards [trunc_parameters hA,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (4*A)] with n H big
  let t := truncEdge A n
  let F := (gaussianReal 0 1).real (Iic t)
  have Q : (n:ℝ)*normalTail 1 t ≤ 2*A := H.2.2.2.2.2
  have f : F=1-normalTail 1 t := by rw [normalTail_compl]; ring
  have half : 1/2 ≤ F := by
    by_contra! less
    have := mul_lt_mul_of_pos_left (show 1/2 < normalTail 1 t by linarith) (show 0 < (n:ℝ) by linarith)
    linarith
  have fp : 0 < F := by linarith
  have upper : F ≤ 1 := measureReal_le_one
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr fp)
  rw [Real.log_inv] at h
  have hi : F⁻¹-1 ≤ 2*(1-F) := by
    apply (mul_le_mul_iff_left₀ fp).mp
    rw [sub_mul,inv_mul_cancel₀ fp.ne',one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 2*F-1 by linarith)]
  refine ⟨fp,?_⟩
  change Real.exp (-(4*A)) ≤ F^n
  rw [←Real.exp_log fp,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have J := mul_le_mul_of_nonneg_left (show -(2*(1-F)) ≤ Real.log F by linarith) (Nat.cast_nonneg n)
  rw [f] at J ⊢; linarith

theorem trunc_product_le (n : ℕ) (t : ℝ) (B : Set (Fin n → ℝ)) :
    ((gaussianReal 0 1).real (Iic t))^n*(Measure.pi (fun _ : Fin n => truncLaw t)).real B ≤
      (envLaw 1 n).real B := by
  let μ := gaussianReal 0 1
  let F := μ (Iic t)
  let ν := truncLaw t
  haveI : IsZeroOrProbabilityMeasure ν := by dsimp [ν,truncLaw]; infer_instance
  have id : Measure.pi (fun _ : Fin n => μ.restrict (Iic t)) =
      F^n • Measure.pi (fun _ : Fin n => ν) := by
    apply Measure.pi_eq; intro s hs
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
    have h (i : Fin n) : (μ.restrict (Iic t)) (s i)=F*ν (s i) := by
      rw [Measure.restrict_apply (hs i),Set.inter_comm]
      exact ((cond_mul_eq_inter measurableSet_Iic (s i) μ).symm.trans (mul_comm ..))
    simp_rw [h]; simp [prod_mul_distrib]
  have order : F^n • Measure.pi (fun _ : Fin n => ν) ≤ envLaw 1 n := by
    rw [←id,←Measure.restrict_pi_pi]; exact Measure.restrict_le_self
  have H := ENNReal.toReal_mono (measure_ne_top (envLaw 1 n) B) (order B)
  simpa only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,F,μ,ν] using H

private theorem exp_strip {L : ℝ} (hL : 0 < L) (t v : ℝ) (hv : 0 ≤ v) :
    (∫ z in Ioc (t-v/L) t, L*Real.exp (L*(t-z)))=Real.exp v-1 := by
  rw [←intervalIntegral.integral_of_le (sub_le_self t (div_nonneg hv hL.le))]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t-v/L) (b:=t)
    (f:=fun z : ℝ => -Real.exp (L*(t-z))) (f':=fun z => L*Real.exp (L*(t-z)))
    (fun x _ => by convert (((((hasDerivAt_id x).const_sub t).const_mul L).exp).neg) using 1 <;> simp <;> ring <;> rfl)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [H,show L*(t-(t-v/L))=v by field_simp; ring]; simp; ring

/-- On every fixed depth window the conditional expected count is uniformly within
    one of the exponential edge intensity. The window may be arbitrarily large. -/
theorem trunc_edge_counts {A V : ℝ} (hA : 0 < A) (hV : 0 ≤ V) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ Icc 0 V, let t := truncEdge A n
      |(n:ℝ)*(truncLaw t).real {x | edgeDepth n t x < v}-A*(Real.exp (3*v)-1)| ≤ 1 := by
  let D := 2*(A*Real.sqrt (2*Real.pi))
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  let M := A*Real.exp (3*V)+1
  have mp : 0 < M := by dsimp [M]; positivity
  let η := 1/(4*M+4)
  have ep : 0 < η := by dsimp [η]; positivity
  have em : η*M ≤ 1/2 := by
    dsimp [η]; rw [one_div_mul_eq_div,div_le_iff₀ (by linarith)]; linarith
  have e1 : η ≤ 1/2 := by dsimp [η]; rw [div_le_iff₀ (by linarith)]; linarith
  let C := D*(3*V)+(3*V)^2
  filter_upwards [trunc_parameters hA,extremeScale_atTop.eventually_gt_atTop (C/η),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2*A/η)] with n H big N
  let L := extremeScale n
  let t := truncEdge A n
  let F := (gaussianReal 0 1).real (Iic t)
  have lp : 0 < L := zero_lt_one.trans_le H.1
  have f : F=1-normalTail 1 t := by rw [normalTail_compl]; ring
  have tail : normalTail 1 t ≤ η := by
    have h := (div_lt_iff₀ ep).mp N
    by_contra! fail
    have J := mul_lt_mul_of_pos_left fail (lt_trans (div_pos (mul_pos (by norm_num) hA) ep) N)
    linarith [show n*normalTail 1 t ≤ 2*A from H.2.2.2.2.2]
  have fp : 0 < F := by linarith
  have f1 : F ≤ 1 := measureReal_le_one
  intro v hv
  let y := 3*v
  have yp : 0 ≤ y := mul_nonneg (by norm_num) hv.1
  have yV : y ≤ 3*V := by dsimp [y]; linarith [hv.2]
  let I := Ioc (t-y/L) t
  let g := fun z => L*Real.exp (L*(t-z))
  have density (z : ℝ) (hz : z∈I) :
      ((1-η)*A)*g z ≤ (n:ℝ)*stdPDF z ∧ (n:ℝ)*stdPDF z ≤ A*g z := by
    let w := t-z
    have wp : 0 ≤ w := sub_nonneg.mpr hz.2
    have wL : w*L ≤ y := by have := (lt_div_iff₀ lp).mp (show w < y/L by dsimp [w]; linarith [hz.1]); linarith
    have wb : w ≤ 3*V := by nlinarith [mul_nonneg wp (sub_nonneg.mpr H.1)]
    have diff : 0 ≤ L-t := sub_nonneg.mpr H.2.2.1
    let err := (L-t)*w+w^2/2
    have er0 : 0 ≤ err := by dsimp [err]; positivity
    have er1 : err ≤ η := by
      have j := (div_lt_iff₀ ep).mp big
      have d : L-t ≤ D := H.2.2.2.1
      have k := mul_le_mul_of_nonneg_right d (mul_nonneg wp lp.le)
      have m := mul_le_mul_of_nonneg_left (wL.trans yV) D0
      have s := mul_le_mul wb (wL.trans yV) (mul_nonneg wp lp.le) (by linarith : 0 ≤ 3*V)
      apply (mul_le_mul_iff_left₀ lp).mp; dsimp only [C] at j; dsimp only [err]; nlinarith
    have id : (n:ℝ)*stdPDF z=(A*g z)*Real.exp (-err) := by
      have sh := edge_pdf_shift t (-w)
      rw [show t+ -w=z by dsimp [w]; ring] at sh
      rw [sh,←mul_assoc,show (n:ℝ)*stdPDF t=A*L from H.2.2.2.2.1]
      dsimp only [g]; rw [←mul_assoc,mul_assoc (A*L),←Real.exp_add]
      congr 2; dsimp [w,err]; ring
    rw [id]; have gg : 0 ≤ A*g z := mul_nonneg hA.le (mul_nonneg lp.le (Real.exp_pos _).le)
    constructor
    · have h := mul_le_mul_of_nonneg_left ((show 1-η ≤ -err+1 by linarith).trans (Real.add_one_le_exp _)) gg
      linarith
    · exact mul_le_of_le_one_right gg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr er0))
  have gi : IntegrableOn g I := (Continuous.integrableOn_Icc (f:=g) (by dsimp [g]; fun_prop)).mono_set Ioc_subset_Icc_self
  have pi := (integrable_gaussianPDFReal 0 1).integrableOn (s:=I) |>.const_mul (n:ℝ)
  have lo := setIntegral_mono_on (gi.const_mul ((1-η)*A)) pi measurableSet_Ioc (fun z hz => (density z hz).1)
  have up := setIntegral_mono_on pi (gi.const_mul A) measurableSet_Ioc (fun z hz => (density z hz).2)
  have gi' : (∫ z in I,g z)=Real.exp y-1 := exp_strip lp t y yp
  have pdf : (∫ z in I,gaussianPDFReal 0 1 z)=(gaussianReal 0 1).real I := (std_measure I).symm
  simp only [integral_const_mul,gi',pdf] at lo up
  let H₀ := A*(Real.exp y-1)
  have h0 : 0 ≤ H₀ := mul_nonneg hA.le (sub_nonneg.mpr (Real.one_le_exp yp))
  have hM : H₀ ≤ M := by dsimp [H₀,M]; nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr yV) hA.le]
  have ints : Iic t ∩ {x | edgeDepth n t x < v}=I := by
    ext x; change (x ≤ t ∧ L*(t-x)/3 < v) ↔ t-y/L < x ∧ x ≤ t
    have e : t-y/L < x ↔ (t-x)*L < y := by rw [←lt_div_iff₀ lp]; constructor <;> intro h <;> linarith
    rw [e]; dsimp only [y]; constructor <;> rintro ⟨h,j⟩ <;> constructor <;> nlinarith
  have id : (truncLaw t).real {x | edgeDepth n t x < v}= (gaussianReal 0 1).real I/F := by
    rw [measureReal_def,truncLaw,cond_apply measurableSet_Iic,ints,ENNReal.toReal_mul,ENNReal.toReal_inv]
    dsimp [F,measureReal_def]; ring
  change |(n:ℝ)*(truncLaw t).real {x | edgeDepth n t x < v}-H₀| ≤ 1
  rw [id,←mul_div_assoc,abs_le]; constructor
  · suffices H : (H₀-1)*F ≤ (n:ℝ)*(gaussianReal 0 1).real I by linarith [(le_div_iff₀ fp).mpr H]
    have j := mul_le_mul_of_nonneg_left hM ep.le
    have l : (1-η)*H₀ ≤ (n:ℝ)*(gaussianReal 0 1).real I := by dsimp [H₀]; linarith
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr f1)]
  · rw [sub_le_iff_le_add,div_le_iff₀ fp]
    have j := mul_le_mul_of_nonneg_left hM ep.le
    have l : (n:ℝ)*(gaussianReal 0 1).real I ≤ H₀ := up
    nlinarith [mul_nonneg h0 (show 0 ≤ F-(1-η) by linarith)]
end MoeStraggler
