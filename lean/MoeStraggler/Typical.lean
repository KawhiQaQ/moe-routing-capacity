module
public import MoeStraggler.GaussianTail

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

abbrev Environment := (n : ℕ) ×' (Fin n → ℝ)
noncomputable def envLaw (v : NNReal) (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 v)
instance (v : NNReal) (n : ℕ) : IsProbabilityMeasure (envLaw v n) := by unfold envLaw; infer_instance

/-- Convergence along this filter is convergence in probability for the triangular
    array, without choosing a joint coupling for different expert counts. -/
def typical (v : NNReal) : Filter Environment where
  sets := {s | Tendsto (fun n => (envLaw v n).real {u | (⟨n,u⟩ : Environment) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (fun _ h => fun h' => h (hst h'))) hs
  inter_sets := by
    intro s t hs ht
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using hs.add ht)
    intro n
    exact (measureReal_mono (show {u | (⟨n,u⟩ : Environment) ∉ s ∩ t} ⊆
      {u | (⟨n,u⟩ : Environment) ∉ s} ∪ {u | (⟨n,u⟩ : Environment) ∉ t} by
        intro u h; by_cases hh : (⟨n,u⟩ : Environment) ∈ s
        · exact Or.inr (fun f => h ⟨hh,f⟩)
        · exact Or.inl hh)).trans (measureReal_union_le _ _)

theorem typical_iff (v : NNReal) (P : Environment → Prop) :
    (∀ᶠ x in typical v, P x) ↔
      Tendsto (fun n => (envLaw v n).real {u | ¬P ⟨n,u⟩}) atTop (𝓝 0) := Iff.rfl

/-- The triangular probability filter is proper. -/
instance typicalNeBot (v : NNReal) : NeBot (typical v) := by
  constructor
  intro h
  have H : (∅ : Set Environment) ∈ typical v := by rw [h]; simp
  change Tendsto (fun n => (envLaw v n).real {u | (⟨n,u⟩ : Environment) ∉ (∅ : Set Environment)}) atTop (𝓝 0) at H
  simp [measureReal_def] at H

theorem typical_size (v : NNReal) : Tendsto (fun x : Environment => x.1) (typical v) atTop := by
  apply tendsto_atTop.mpr; intro k; apply (typical_iff _ _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn; simp [hn]

/-- Convert a log-limit to eventual comparisons against real powers. -/
theorem exponent_window {F : ℕ → ℝ} {z : ℝ} (hp : ∀ᶠ n in atTop, 0<F n)
    (h : Tendsto (fun n : ℕ => Real.log (F n)/Real.log n) atTop (𝓝 z))
    {lo hi : ℝ} (hl : lo<z) (hu : z<hi) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^lo < F n ∧ F n < (n:ℝ)^hi := by
  filter_upwards [h.eventually (Ioo_mem_nhds hl hu),hp,eventually_gt_atTop 1] with n hw hF hn
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have L := Real.log_pos hn'
  constructor
  · apply (Real.log_lt_log_iff (by positivity) hF).mp
    rw [Real.log_rpow (by positivity)]; exact (lt_div_iff₀ L).mp hw.1
  · apply (Real.log_lt_log_iff hF (by positivity)).mp
    rw [Real.log_rpow (by positivity)]; exact (div_lt_iff₀ L).mp hw.2

noncomputable def hits {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i, (Ioi t).indicator (fun _ => (1:ℝ)) (u i)

theorem hit_moments (n : ℕ) (v : NNReal) (t : ℝ) :
    (∫ u, hits t u ∂envLaw v n) = n*normalTail v t ∧
    variance (hits t) (envLaw v n) ≤ n*normalTail v t ∧ MemLp (hits t) 2 (envLaw v n) := by
  let μ := gaussianReal 0 v
  let f := (Ioi t).indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 μ := (memLp_const 1).indicator measurableSet_Ioi.nullMeasurableSet
  have hi (i : Fin n) : MemLp (fun u : Fin n → ℝ => f (u i)) 2 (envLaw v n) :=
    hf.comp_measurePreserving (measurePreserving_eval _ _)
  have eqn : (hits (n:=n) t) = ∑ i : Fin n, (fun u : Fin n → ℝ => f (u i)) := by ext; simp [hits,f]
  have mean : ∫ y, f y ∂μ = normalTail v t := integral_indicator_one measurableSet_Ioi
  rw [eqn]
  constructor
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    simp_rw [show ∀ i : Fin n, (∫ u : Fin n → ℝ, f (u i) ∂envLaw v n) = normalTail v t from
      fun i => (integral_comp_eval (μ:=fun _ : Fin n => μ) (i:=i) hf.aestronglyMeasurable).trans mean]
    simp
  constructor
  · unfold envLaw
    rw [variance_sum_pi (X:=fun _ : Fin n => f) (fun _ => hf)]
    have vv := variance_le_expectation_sq hf.aestronglyMeasurable
    have sq : f^2 = f := by ext x; by_cases h : x ∈ Ioi t <;> simp [f,h,Pi.pow_apply]
    rw [sq,mean] at vv
    simpa using mul_le_mul_of_nonneg_left vv (by positivity : 0≤(n:ℝ))
  · rw [←eqn]; unfold hits
    exact memLp_finsetSum _ (fun i _ => hi i)

theorem gaussian_hits_concentrate {v : NNReal} {t : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => n*normalTail v (t n)) atTop atTop) :
    ∀ᶠ x in typical v, ((x.1:ℝ)*normalTail v (t x.1))/2 ≤ hits (t x.1) x.2 ∧
      hits (t x.1) x.2 ≤ 2*((x.1:ℝ)*normalTail v (t x.1)) := by
  apply (typical_iff _ _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (show Tendsto (fun n : ℕ => 4/(n*normalTail v (t n))) atTop (𝓝 0) from tendsto_const_nhds.div_atTop h)
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  let m := (n:ℝ)*normalTail v (t n)
  have hm : 0 < m := hn
  obtain ⟨mean,variance,lp⟩ := hit_moments n v (t n)
  have hc := meas_ge_le_variance_div_sq lp (half_pos hm)
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),mean] at bound
  apply (measureReal_mono (μ:=envLaw v n) (show
    {u | ¬ (m/2 ≤ hits (t n) u ∧ hits (t n) u ≤ 2*m)} ⊆
    {u | m/2 ≤ |hits (t n) u - m|} by
      intro u hu; change m/2 ≤ |hits (t n) u - m|
      by_cases hh : m/2 ≤ hits (t n) u
      · have hh' : ¬ hits (t n) u ≤ 2*m := fun z => hu ⟨hh,z⟩
        exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _))).trans
  apply bound.trans
  change _ ≤ 4/m
  exact (div_le_div_of_nonneg_right variance (sq_nonneg _)).trans_eq (by dsimp only [m]; field_simp; norm_num)

end MoeStraggler
