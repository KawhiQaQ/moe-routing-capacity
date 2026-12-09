module
public import MoeStraggler.Typical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

abbrev edgeIntensity : ℝ := 1000000
noncomputable def modelCount (v : ℝ) := edgeIntensity*(Real.exp (3*v)-1)
noncomputable def depthCount {n : ℕ} (z : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ i, if z i < v then 1 else 0
noncomputable def edgeWeight (v : ℝ) := 2*Real.exp (-2*v)
noncomputable def edgeError {n : ℕ} (z : Fin n → ℝ) (V : ℝ) :=
  ∫ v in Ioc 0 V, edgeWeight v*|depthCount z v-modelCount v|

private theorem count_moment {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ) :
    let P := Measure.pi (fun _ : Fin n => μ)
    let C := fun u : Fin n → ℝ => depthCount (g ∘ u) v
    let m := (n:ℝ)*μ.real {x | g x < v}
    (∫ u,|C u-m| ∂P)^2 ≤ m := by
  classical
  let s := {x | g x < v}
  let f := s.indicator (fun _ => (1:ℝ))
  let P := Measure.pi (fun _ : Fin n => μ)
  let C := fun u : Fin n → ℝ => depthCount (g ∘ u) v
  let m := (n:ℝ)*μ.real s
  have hs : MeasurableSet s := measurableSet_lt hg measurable_const
  have mem : MemLp f 2 μ := (memLp_const (1:ℝ)).indicator hs.nullMeasurableSet
  have cf (u) : C u=∑ i,f (u i) := by simp [C,depthCount,f,s,indicator_apply]
  have mom : ∫ u,C u ∂P=m := by
    simp_rw [cf]; rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (i:=i) (μ:=fun _ : Fin n => μ) (mem.integrable (by norm_num)))]
    simp_rw [integral_comp_eval (μ:=fun _ : Fin n => μ) mem.aestronglyMeasurable]
    simp [m,f,integral_indicator hs]
  have cm : MemLp C 2 P := by
    have h : C=fun u => ∑ i,f (u i) := funext cf
    rw [h]; exact memLp_finsetSum _ (fun i _ => mem.comp_measurePreserving (measurePreserving_eval _ i))
  have var : variance C P ≤ m := by
    have eqn : C=∑ i : Fin n, (fun u => f (u i)) := by funext u; simpa using cf u
    rw [eqn,variance_sum_pi (X:=fun _ : Fin n => f) (fun _ => mem)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (variance_le_expectation_sq mem.aestronglyMeasurable).trans
    have h (x) : f x ^ 2=f x := by by_cases H : x∈s <;> simp [f,H]
    change (∫ z,f z^2 ∂μ) ≤ μ.real s
    simp_rw [h]; simp [f,integral_indicator hs]
  have ab : MemLp (fun u => |C u-m|) 2 P := (cm.sub (memLp_const m)).norm
  have h := variance_nonneg (fun u => |C u-m|) P
  rw [variance_eq_sub ab] at h
  rw [variance_eq_integral cm.aemeasurable,mom] at var
  simp only [Pi.pow_apply,sq_abs] at h
  change (∫ u,|C u-m| ∂P)^2 ≤ m
  linarith

theorem depth_count_mad {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g) {v : ℝ} (hv : 0 ≤ v)
    (close : |(n:ℝ)*μ.real {x | g x < v}-modelCount v| ≤ 1) :
    ∫ u,|depthCount (g ∘ u) v-modelCount v| ∂Measure.pi (fun _ : Fin n => μ) ≤
      1002*Real.exp (3*v/2) := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let C := fun u : Fin n → ℝ => depthCount (g ∘ u) v
  let m := (n:ℝ)*μ.real {x | g x < v}
  have cm : Measurable C := by
    apply Finset.measurable_fun_sum; intro i _; apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (hg.comp (measurable_pi_apply i)) measurable_const
  have bnd (u) : 0 ≤ C u ∧ C u ≤ n := by
    constructor
    · apply sum_nonneg; intro i _; split <;> norm_num
    · apply (sum_le_sum (f:=fun i => if (g ∘ u) i < v then (1:ℝ) else 0) (g:=fun _ => 1)
        (fun _ _ => by split <;> norm_num)).trans_eq; simp
  have ci : Integrable C P := (MemLp.of_bound (p:=1) cm.aestronglyMeasurable (n:ℝ)
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs,abs_of_nonneg (bnd u).1]; exact (bnd u).2)).integrable (by norm_num)
  have dom := integral_mono (μ:=P) (ci.sub (integrable_const (modelCount v))).abs
    ((ci.sub (integrable_const m)).abs.add (integrable_const (1:ℝ))) (fun u =>
      (abs_sub_le (C u) m (modelCount v)).trans (add_le_add_right close _))
  simp only [Pi.add_apply,Pi.sub_apply] at dom
  have ai : Integrable (fun x => |C x-m|) P := (ci.sub (integrable_const m)).abs
  rw [integral_add ai (integrable_const (1:ℝ)),integral_const] at dom
  have H := count_moment (n:=n) μ g hg v
  change (∫ u,|C u-m| ∂P)^2 ≤ m at H
  let e := Real.exp (3*v/2)
  have ep : 1 ≤ e := Real.one_le_exp (by linarith)
  have eqn : Real.exp (3*v)=e^2 := by rw [show 3*v=3*v/2+3*v/2 by ring,Real.exp_add]; ring
  have c := (abs_le.mp close).2
  change m-modelCount v ≤ 1 at c
  dsimp only [modelCount] at c; rw [eqn] at c
  have bound : (∫ u,|C u-m| ∂P) ≤ 1001*e := by
    by_contra! h
    nlinarith [mul_pos (show 0 < (∫ u,|C u-m| ∂P)-1001*e by linarith) (show 0 < (∫ u,|C u-m| ∂P)+1001*e by linarith),sq_nonneg e]
  simp only [probReal_univ,one_smul] at dom
  change (∫ u,|C u-modelCount v| ∂P) ≤ 1002*e
  linarith

/-- A single event controls every partial integrated count error, and the count at
    the far endpoint. Its probability bound is independent of the window length. -/
theorem critical_count_event {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g) {V : ℝ} (hV : 0 ≤ V)
    (close : ∀ v ∈ Icc 0 V, |(n:ℝ)*μ.real {x | g x < v}-modelCount v| ≤ 1) :
    1/2 ≤ (Measure.pi (fun _ : Fin n => μ)).real {u |
      edgeError (g ∘ u) V ≤ edgeIntensity/2 ∧
      |depthCount (g ∘ u) V-modelCount V| ≤ edgeIntensity*Real.exp (3*V/2)} := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let I := Ioc 0 V
  let windowLaw := volume.restrict I
  let C := fun (u : Fin n → ℝ) (v : ℝ) => depthCount (g ∘ u) v
  let f := fun (u : Fin n → ℝ) (v : ℝ) => edgeWeight v*|C u v-modelCount v|
  let J := fun u : Fin n → ℝ => edgeError (g ∘ u) V
  have mC : Measurable (Function.uncurry C) := by
    change Measurable (fun x : (Fin n → ℝ) × ℝ => ∑ i, if g (x.1 i)<x.2 then (1:ℝ) else 0)
    apply Finset.measurable_fun_sum; intro i _; apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (hg.comp ((measurable_pi_apply i).comp measurable_fst)) measurable_snd
  have mf : Measurable (Function.uncurry f) := by
    dsimp only [Function.uncurry,f]; apply Measurable.mul (by unfold edgeWeight; fun_prop)
    exact (mC.sub (by unfold modelCount; fun_prop)).abs
  have bounds (u) (v) : 0 ≤ C u v ∧ C u v ≤ n := by
    constructor
    · apply sum_nonneg; intro i _; split <;> norm_num
    · apply (sum_le_sum (f:=fun i => if (g ∘ u) i < v then (1:ℝ) else 0) (g:=fun _ => 1)
        (fun _ _ => by split <;> norm_num)).trans_eq; simp
  have pos (u v) : 0 ≤ f u v := by dsimp [f,edgeWeight]; positivity
  have bound (u) (v) (h : v∈I) : ‖f u v‖ ≤ 2*((n:ℝ)+edgeIntensity*Real.exp (3*V)) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pos u v)]
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    · dsimp [edgeWeight]; nlinarith [Real.exp_le_one_iff.mpr (show -2*v ≤ 0 by linarith [h.1])]
    · apply abs_le.mpr; dsimp [modelCount]
      have hh := Real.exp_le_exp.mpr (show 3*v ≤ 3*V by linarith [h.2])
      have e := Real.one_le_exp (show 0 ≤ 3*v by linarith [h.1]); constructor <;> linarith [(bounds u v).1,(bounds u v).2,Real.exp_pos (3*V),Nat.cast_nonneg (α:=ℝ) n]
  haveI : IsFiniteMeasure windowLaw := by dsimp [windowLaw,I]; exact isFiniteMeasure_restrict.2 (by simp)
  have fi : Integrable (Function.uncurry f) (P.prod windowLaw) := by
    apply (integrable_const (2*((n:ℝ)+edgeIntensity*Real.exp (3*V)))).mono' mf.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (by exact (measurableSet_le mf.norm measurable_const))]
    filter_upwards with u; filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioc] with v hv
    exact bound u v hv
  have Ji : Integrable J P := fi.integral_prod_left
  have Jpos (u) : 0 ≤ J u := integral_nonneg fun v => pos u v
  have EJ : ∫ u,J u ∂P ≤ 4008 := by
    change (∫ u,∫ v,f u v ∂windowLaw ∂P) ≤ 4008
    rw [integral_integral_swap fi]
    let h := fun v : ℝ => 2004*Real.exp (-(1/2:ℝ)*v)
    have hInt : IntegrableOn h (Ioi 0) := (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).const_mul 2004
    have sub : I ⊆ Ioi 0 := fun _ hx => hx.1
    apply (integral_mono_ae fi.integral_prod_right (hInt.mono_set sub) ?_).trans
    · apply (setIntegral_mono_set hInt (Eventually.of_forall fun _ => by dsimp [h]; positivity) (Eventually.of_forall fun _ => fun h => sub h)).trans
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]; norm_num
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioc] with v hv
      change (∫ u,edgeWeight v*|C u v-modelCount v| ∂P) ≤ h v
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (depth_count_mad μ hg hv.1.le (close v ⟨hv.1.le,hv.2⟩))
        (show 0 ≤ edgeWeight v by dsimp [edgeWeight]; positivity)).trans_eq
      dsimp [edgeWeight,h]; rw [show 2*Real.exp (-2*v)*(1002*Real.exp (3*v/2))=2004*(Real.exp (-2*v)*Real.exp (3*v/2)) by ring,←Real.exp_add]; congr 2; ring
  let G := fun u => |C u V-modelCount V|
  let a := Real.exp (-(3*V/2))
  have a0 : 0 < a := Real.exp_pos _
  have mG : Measurable G := ((mC.comp (measurable_id.prodMk measurable_const)).sub measurable_const).abs
  have Gi : Integrable G P := by
    apply (integrable_const ((n:ℝ)+|modelCount V|)).mono' mG.aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
    apply (abs_sub _ _).trans; rw [abs_of_nonneg (bounds u V).1]; linarith [(bounds u V).2]
  let X := fun u => J u+a*G u
  have Xi : Integrable X P := Ji.add (Gi.const_mul a)
  have X0 (u) : 0 ≤ X u := add_nonneg (Jpos u) (mul_nonneg a0.le (abs_nonneg _))
  have EX : ∫ u,X u ∂P ≤ 5010 := by
    rw [show (∫ u,X u ∂P)=(∫ u,J u ∂P)+a*(∫ u,G u ∂P) by exact (integral_add Ji (Gi.const_mul a)).trans (by rw [integral_const_mul])]
    have m := mul_le_mul_of_nonneg_left (depth_count_mad μ hg hV (close V ⟨hV,le_rfl⟩)) a0.le
    change a*(∫ u,G u ∂P) ≤ a*(1002*Real.exp (3*V/2)) at m
    rw [mul_left_comm,show a*Real.exp (3*V/2)=1 by dsimp [a]; rw [←Real.exp_add]; simp] at m
    linarith
  let bad := {u | edgeIntensity/2 ≤ X u}
  have H := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=X) (Eventually.of_forall X0) Xi (edgeIntensity/2)
  have badSmall : P.real bad ≤ 1/2 := by change edgeIntensity/2*P.real bad ≤ _ at H; linarith
  have mb : MeasurableSet bad := measurableSet_le measurable_const ((mf.stronglyMeasurable.integral_prod_right' (ν:=windowLaw)).measurable.add (measurable_const.mul mG))
  have cp := measureReal_compl mb (μ:=P)
  apply (show 1/2 ≤ P.real badᶜ by rw [cp,probReal_univ]; linarith).trans
  apply measureReal_mono (μ:=P) _ (measure_ne_top _ _)
  intro u hu
  have low : X u < edgeIntensity/2 := lt_of_not_ge hu
  have both : J u ≤ edgeIntensity/2 ∧ a*G u ≤ edgeIntensity/2 := by
    dsimp only [X] at low; constructor <;> linarith [Jpos u,mul_nonneg a0.le (abs_nonneg (C u V-modelCount V))]
  refine ⟨both.1,?_⟩
  apply (mul_le_mul_iff_right₀ a0).mp
  change a*G u ≤ a*(edgeIntensity*Real.exp (3*V/2))
  rw [mul_left_comm,show a*Real.exp (3*V/2)=1 by dsimp [a]; rw [←Real.exp_add]; simp]; linarith [both.2]
end MoeStraggler
