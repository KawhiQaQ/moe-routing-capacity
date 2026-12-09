module
public import MoeStraggler.MicroscopicGate

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- Independent Gaussian context means of variance a and within-batch noise of
    variance b. This is the conditional probability that all scores are ≤ t. -/
noncomputable def conditionalMaxCDF {ι : Type*} [Fintype ι] (b : NNReal) (t : ℝ) (u : ι → ℝ) : ℝ :=
  ∏ i, (gaussianReal 0 b).real (Set.Iic (t-u i))

private theorem cdf_kernel_meas (b : NNReal) (t : ℝ) :
    Measurable (fun x : ℝ => gaussianReal 0 b (Set.Iic (t-x))) := by
  apply Antitone.measurable
  intro x y h
  exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith))

private theorem kernel_average (a b : NNReal) (t : ℝ) :
    (∫ x, (gaussianReal 0 b).real (Set.Iic (t-x)) ∂gaussianReal 0 a) =
      (gaussianReal 0 (a+b)).real (Set.Iic t) := by
  let μ := gaussianReal 0 a
  let ν := gaussianReal 0 b
  have conv : μ ∗ ν = gaussianReal 0 (a+b) := by
    simpa [μ,ν] using (gaussianReal_conv_gaussianReal (m₁:=0) (m₂:=0) (v₁:=a) (v₂:=b))
  have pre (x : ℝ) : {y : ℝ | x+y ≤ t} = Set.Iic (t-x) := by
    ext y; change x+y ≤ t ↔ y ≤ t-x; constructor <;> intro h <;> linarith
  rw [←conv,measureReal_def,Measure.conv,Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
  change (∫ x, (ν (Set.Iic (t-x))).toReal ∂μ) = (∫⁻ x, ν {y | x+y ≤ t} ∂μ).toReal
  simp_rw [pre]
  exact integral_toReal (cdf_kernel_meas b t).aemeasurable (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))

theorem gaussian_max_environment_average {ι : Type*} [Fintype ι] (a b : NNReal) (t : ℝ) :
    (∫ u : ι → ℝ, conditionalMaxCDF b t u ∂Measure.pi (fun _ => gaussianReal 0 a)) =
      ((gaussianReal 0 (a+b)).real (Set.Iic t))^(Fintype.card ι) := by
  unfold conditionalMaxCDF
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => (gaussianReal 0 b).real (Set.Iic (t-x))), kernel_average]

/-- One good context event simultaneously brackets every expert. This bound is
    over contexts, not over the finite token sample conditional on a context. -/
theorem gaussian_environment_bad {ι : Type*} [Fintype ι] (a b : NNReal)
    (lo hi δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 a)
    μ.real ({u | δ ≤ conditionalMaxCDF b lo u} ∪ {u | ε ≤ 1 - conditionalMaxCDF b hi u}) ≤
      ((gaussianReal 0 (a+b)).real (Set.Iic lo))^(Fintype.card ι)/δ +
      (1-((gaussianReal 0 (a+b)).real (Set.Iic hi))^(Fintype.card ι))/ε := by
  intro μ
  have prob (t : ℝ) (u : ι → ℝ) : conditionalMaxCDF b t u ∈ Set.Icc 0 1 := by
    constructor
    · exact prod_nonneg (fun _ _ => measureReal_nonneg)
    · unfold conditionalMaxCDF
      calc _ ≤ ∏ _i : ι, (1:ℝ) := prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun i _ => by
             simpa [measureReal_def] using (measureReal_mono (μ:=gaussianReal 0 b) (Set.subset_univ (Set.Iic (t-u i)))))
           _ = _ := by simp
  have int (t : ℝ) : Integrable (conditionalMaxCDF b t) μ := by
    apply Integrable.of_bound (C:=1)
    · apply Measurable.aestronglyMeasurable
      unfold conditionalMaxCDF
      apply Finset.measurable_prod
      intro i _
      exact ((cdf_kernel_meas b t).ennreal_toReal.comp (measurable_pi_apply i))
    · exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (prob t x).1]; exact (prob t x).2)
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · apply (le_div_iff₀ hδ).mpr
    simpa [mul_comm,μ,gaussian_max_environment_average] using
      (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (Filter.Eventually.of_forall (fun u => (prob lo u).1)) (int lo) δ)
  · apply (le_div_iff₀ hε).mpr
    have h := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun u => 1-conditionalMaxCDF b hi u)
      (Filter.Eventually.of_forall (fun u => sub_nonneg.mpr (prob hi u).2))
      ((integrable_const 1).sub (int hi)) ε
    rw [integral_sub (integrable_const 1) (int hi)] at h
    simpa [μ,gaussian_max_environment_average,mul_comm] using h

theorem shift_cdf (u t : ℝ) (b : NNReal) :
    (gaussianReal u b).real (Set.Iic t) = (gaussianReal 0 b).real (Set.Iic (t-u)) := by
  have shift : (gaussianReal 0 b).map (u+·) = gaussianReal u b := by
    simpa using gaussianReal_map_const_add (μ:=0) (v:=b) u
  have hs : (u+·) ⁻¹' (Set.Iic t) = Set.Iic (t-u) := by
    ext y; change u+y ≤ t ↔ y ≤ t-u; constructor <;> intro h <;> linarith
  rw [←shift,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic,hs,measureReal_def]

noncomputable def conditionalWinner {ι : Type*} [Fintype ι] (b : NNReal) (u : ι → ℝ) (i : ι) : ℝ :=
  (Measure.pi (fun j => gaussianReal (u j) b)).real (winnerSet {i})

/-- A finite probability certificate on all individual quenched routing masses
    in the microscopic model, averaged over iid Gaussian environments. -/
theorem gaussian_all_winners {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : NNReal) (lo hi δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 a)
    let tail := fun t : ℝ => 1 - (gaussianReal 0 b).real (Set.Iic t)
    μ.real {u | ∃ i, conditionalWinner b u i < (1-ε)*tail (hi-u i) ∨
                      tail (lo-u i)+δ < conditionalWinner b u i} ≤
      ((gaussianReal 0 (a+b)).real (Set.Iic lo))^(Fintype.card ι)/δ +
      (1-((gaussianReal 0 (a+b)).real (Set.Iic hi))^(Fintype.card ι))/ε := by
  classical
  intro μ tail
  apply le_trans _ (gaussian_environment_bad (ι:=ι) a b lo hi δ ε hδ hε)
  refine measureReal_mono ?_ (by dsimp [μ]; exact measure_ne_top _ _)
  rintro u ⟨i,hi'⟩
  by_contra hn
  have hlo : conditionalMaxCDF b lo u < δ := lt_of_not_ge (fun h => hn (Or.inl h))
  have hhi : 1-conditionalMaxCDF b hi u < ε := lt_of_not_ge (fun h => hn (Or.inr h))
  have h := gaussian_argmax_bracket u (fun _ => b) {i} lo hi
  dsimp only at h
  have localshift (j : ι) (t : ℝ) := shift_cdf (u j) t b
  simp only [localshift,prod_singleton] at h
  let f := fun j => (gaussianReal 0 b).real (Set.Iic (hi-u j))
  let out := ∏ j ∈ ({i} : Finset ι)ᶜ, f j
  have hprod : out*f i = conditionalMaxCDF b hi u := by
    simpa [out,f,conditionalMaxCDF] using prod_compl_mul_prod ({i}:Finset ι) f
  have hf : f i ≤ 1 := by
    simpa [f,measureReal_def] using measureReal_mono (μ:=gaussianReal 0 b) (Set.subset_univ (Set.Iic (hi-u i)))
  have hout : 0 ≤ out := prod_nonneg (fun _ _ => measureReal_nonneg)
  have hh : 1-ε ≤ out := by
    have := mul_le_mul_of_nonneg_left hf hout; linarith
  have hlower := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hf)
  change out - conditionalMaxCDF b hi u ≤ conditionalWinner b u i ∧
    conditionalWinner b u i ≤ tail (lo-u i)+conditionalMaxCDF b lo u at h
  rcases hi' with bad|bad
  · change conditionalWinner b u i < (1-ε)*(1-f i) at bad
    nlinarith [h.1]
  · linarith [h.2]

end MoeStraggler
