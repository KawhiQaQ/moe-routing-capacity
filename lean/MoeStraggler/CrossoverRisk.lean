module
public import MoeStraggler.GaussianCrossover

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

theorem measurable_heterogeneous_winner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : Ω → Fin n → ℝ) (hm : ∀ i, Measurable fun u => m u i) (v : Fin n → NNReal) (i : Fin n) :
    Measurable (fun u => heterogeneousWinner (m u) v i) := by
  let P := Measure.pi (fun j => gaussianReal 0 (v j))
  let S := {z : Ω × (Fin n → ℝ) | ∀ j, m z.1 j+z.2 j ≤ m z.1 i+z.2 i}
  have hs : MeasurableSet S := by
    rw [show S = ⋂ j, {z : Ω × (Fin n → ℝ) | m z.1 j+z.2 j ≤ m z.1 i+z.2 i} by ext; simp [S]]
    apply MeasurableSet.iInter; intro j
    apply measurableSet_le <;> exact ((hm _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  have hwin : MeasurableSet (winnerSet ({i} : Finset (Fin n))) := by
    rw [show winnerSet ({i} : Finset (Fin n)) = ⋂ j, {z : Fin n → ℝ | z j≤z i} by ext; simp [winnerSet]]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have eqn (u : Ω) : heterogeneousWinner (m u) v i = (P (Prod.mk u ⁻¹' S)).toReal := by
    let f := fun (z : Fin n → ℝ) j => m u j+z j
    have law : P.map f = Measure.pi (fun j => gaussianReal (m u j) (v j)) := by
      dsimp [P,f]
      rw [Measure.pi_map_pi (f:=fun j t => m u j+t) (fun _ => by fun_prop)]
      simp [gaussianReal_map_const_add]
    unfold heterogeneousWinner; rw [measureReal_def,←law,Measure.map_apply (by dsimp [f]; fun_prop) hwin]
    congr 2; ext z; simp [f,S,winnerSet]
  simp_rw [eqn]; exact (measurable_measure_prodMk_left (ν:=P) hs).ennreal_toReal

theorem small_bounded_mean (v : NNReal) (F : Environment → ℝ) (mf : ∀ n, Measurable (fun u => F ⟨n,u⟩))
    (hn : ∀ x, 0≤F x) (hub : ∀ᶠ n : ℕ in atTop, ∀ u, F ⟨n,u⟩≤1)
    (lim : Tendsto F (typical v) (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ u, F ⟨n,u⟩ ∂envLaw v n) atTop (𝓝 0) := by
  apply tendsto_order.mpr; constructor
  · intro r hr; exact Eventually.of_forall fun n => hr.trans_le (integral_nonneg fun u => hn _)
  · intro r hr
    have ev := (typical_iff v (fun x => F x<r/2)).mp (lim.eventually (gt_mem_nhds (half_pos hr)))
    filter_upwards [ev.eventually (gt_mem_nhds (half_pos hr)),hub] with n prob bound
    let A := {u : Fin n → ℝ | ¬ F ⟨n,u⟩<r/2}
    have mA : MeasurableSet A := (measurableSet_lt (mf n) measurable_const).compl
    have I : Integrable (A.indicator fun _ => (1:ℝ)) (envLaw v n) := (integrable_const _).indicator mA
    have upper (u : Fin n → ℝ) : F ⟨n,u⟩ ≤ r/2+A.indicator (fun _ => (1:ℝ)) u := by
      by_cases h : u∈A
      · rw [indicator_of_mem h]; linarith [bound u]
      · rw [indicator_of_notMem h]; have : ¬¬ F ⟨n,u⟩<r/2 := h; linarith [not_not.mp this]
    have H := integral_mono_of_nonneg (μ:=envLaw v n) (Eventually.of_forall fun u => hn ⟨n,u⟩)
      ((integrable_const (r/2)).add I) (Eventually.of_forall upper)
    simp only [Pi.add_apply] at H
    have IA : (∫ u : Fin n → ℝ, A.indicator (fun _ => (1:ℝ)) u ∂envLaw v n)=(envLaw v n).real A :=
      integral_indicator_one mA
    rw [integral_add (integrable_const _) I,IA,integral_const] at H
    have one : (envLaw v n).real Set.univ=1 := by simp [measureReal_def]
    rw [one,one_smul] at H
    change (envLaw v n).real A<r/2 at prob; linarith

private theorem mean_tv {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → ι → ℝ) (sp : ∀ u, ∑ i,p u i=1) (sq : ∫ u, (∑ i,q u i) ∂μ=1)
    (Q : Integrable (fun u => ∑ i,q u i) μ) (F : Ω → ℝ) (hF : ∀ u, F u=∑ i,max 0 (p u i-q u i))
    (Fi : Integrable F μ) :
    2*(∫ u,F u ∂μ)=∫ u, (∑ i, |p u i-q u i|) ∂μ := by
  have iden (u : Ω) : ∑ i, |p u i-q u i|=2*F u+(∑ i,q u i)-1 := by
    have term (i : ι) : |p u i-q u i|=2*max 0 (p u i-q u i)+q u i-p u i := by
      rcases le_total 0 (p u i-q u i) with h|h
      · rw [abs_of_nonneg h,max_eq_right h]; ring
      · rw [abs_of_nonpos h,max_eq_left h]; ring
    calc _ = ∑ i, (2*max 0 (p u i-q u i)+q u i-p u i) := sum_congr rfl fun i _ => term i
         _ = _ := by rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sp,hF]
  have M2 : Integrable (fun u => 2*F u) μ := Fi.const_mul 2
  have M3 : Integrable (fun u => 2*F u+∑ i,q u i) μ := M2.add Q
  apply Eq.trans _ (integral_congr_ae (μ:=μ) (Eventually.of_forall fun u => (iden u).symm))
  rw [integral_sub M3 (integrable_const (1:ℝ)),integral_add M2 Q,integral_const_mul,sq]; simp

private noncomputable def oracleFrac {n : ℕ} (ell σ u : Fin n → ℝ) (i : Fin n) :=
  Real.exp (ell i+σ i*u i-(σ i)^2/2)/n

private theorem oracle_integral {n : ℕ} (ell σ : Fin n → ℝ) (i : Fin n) :
    Integrable (fun u => oracleFrac ell σ u i) (envLaw 1 n) ∧
    (∫ u, oracleFrac ell σ u i ∂envLaw 1 n)=Real.exp (ell i)/n := by
  let w := fun j => Real.exp (ell j)
  have eqn : (fun u => oracleFrac ell σ u i) = fun u => logLoad w σ i (u i)/n := by
    funext u; unfold oracleFrac logLoad; dsimp [w]; rw [←Real.exp_add]; congr 2; ring
  have hm := logload_moments w σ i
  have mem := hm.1.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  rw [eqn]; refine ⟨(mem.integrable (by norm_num)).div_const _,?_⟩
  rw [integral_div]; congr 1
  exact (integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (i:=i) hm.1.aestronglyMeasurable).trans hm.2.1

private theorem weak_meas {n : ℕ} (ell σ : Fin n → ℝ) (i : Fin n) :
    Measurable (fun u => weakGate ell σ u i) :=
  measurable_heterogeneous_winner (fun (u : Fin n → ℝ) j => (ell j+σ j*u j)/extremeScale n)
    (fun j => by fun_prop) _ i

private noncomputable def weakExcess {n : ℕ} (ell σ u : Fin n → ℝ) :=
  ∑ i, max 0 (weakGate ell σ u i-oracleFrac ell σ u i)

private theorem excess_meas {n : ℕ} (ell σ : Fin n → ℝ) :
    Measurable (weakExcess ell σ) := by
  unfold weakExcess; apply Finset.measurable_fun_sum; intro i _
  apply measurable_const.max ((weak_meas ell σ i).sub _); unfold oracleFrac; fun_prop

private theorem excess_bound {n : ℕ} (ell σ u : Fin n → ℝ) (sp : ∑ i, weakGate ell σ u i=1) :
    weakExcess ell σ u≤1 := by
  rw [←sp]; apply sum_le_sum; intro i _
  exact max_le measureReal_nonneg (sub_le_self _ (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))

private theorem weak_tv_row {n : ℕ} (hn : 0<n) (ell σ : Fin n → ℝ) (cal : ∑ i,Real.exp (ell i)=(n:ℝ))
    (sp : ∀ u, ∑ i, weakGate ell σ u i=1) :
    2*(∫ u,weakExcess ell σ u ∂envLaw 1 n)=
    ∫ u, (∑ i, |weakGate ell σ u i-oracleFrac ell σ u i|) ∂envLaw 1 n := by
  have qi := oracle_integral ell σ
  have sq : (∫ u, (∑ i, oracleFrac ell σ u i) ∂envLaw 1 n)=1 := by
    rw [integral_finsetSum (univ : Finset (Fin n)) (fun i _ => (qi i).1)]
    calc _ = ∑ i, Real.exp (ell i)/n := sum_congr rfl fun i _ => (qi i).2
         _ = _ := by rw [←sum_div,cal,div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have Fi : Integrable (weakExcess ell σ) (envLaw 1 n) :=
    (integrable_const (1:ℝ)).mono' (excess_meas ell σ).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => le_max_left _ _)]
      exact excess_bound ell σ u (sp u))
  exact mean_tv (envLaw 1 n) (weakGate ell σ) (oracleFrac ell σ) sp sq
    (integrable_finsetSum univ fun i _ => (qi i).1) (weakExcess ell σ) (fun _ => rfl) Fi

private theorem weak_total {n : ℕ} (ell σ : Fin n → ℝ) {K : ℝ}
    (hn : 0<n) (hK : 0≤K) (hs : ∀ i, |σ i|≤K) (big : 2*K+1<extremeScale n) (u : Fin n → ℝ) :
    ∑ i, weakGate ell σ u i=1 := by
  apply heterogeneous_winner_total hn
  intro i
  have H := abs_le.mp (hs i)
  have hh : (σ i)^2 < (extremeScale n)^2 :=
    sq_lt_sq' (by linarith : -extremeScale n<σ i) (by linarith)
  apply Real.toNNReal_pos.mpr; exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos (by linarith))).mpr hh)

private theorem excess_limit (ell σ : (n : ℕ) → Fin n → ℝ) {K : ℝ} (hK : 0≤K)
    (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i, Real.exp (ell n i)=(n:ℝ)) :
    Tendsto (fun x : Environment => weakExcess (ell x.1) (σ x.1) x.2) (typical 1) (𝓝 0) := by
  let F := fun x : Environment => weakExcess (ell x.1) (σ x.1) x.2
  let G := fun x : Environment => ∑ i, |weakGate (ell x.1) (σ x.1) x.2 i-oracleFrac (ell x.1) (σ x.1) x.2 i|
  have bound (x : Environment) : F x ≤ G x :=
    sum_le_sum fun i _ => max_le (abs_nonneg _) (le_abs_self _)
  have L : Tendsto G (typical 1) (𝓝 0) := gaussian_lognormal_crossover ell σ hK hell hs cal
  exact squeeze_zero (f:=F) (g:=G) (fun x => sum_nonneg fun _ _ => le_max_left _ _) bound L

private theorem excess_mean_limit (ell σ : (n : ℕ) → Fin n → ℝ) {K : ℝ} (hK : 0≤K)
    (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i, Real.exp (ell n i)=(n:ℝ)) :
    Tendsto (fun n : ℕ => ∫ u, weakExcess (ell n) (σ n) u ∂envLaw 1 n) atTop (𝓝 0) := by
  let F := fun x : Environment => weakExcess (ell x.1) (σ x.1) x.2
  apply small_bounded_mean 1 F (fun n => excess_meas (ell n) (σ n))
  · intro x; exact sum_nonneg fun _ _ => le_max_left _ _
  · filter_upwards [eventually_gt_atTop 0,extremeScale_atTop.eventually_gt_atTop (2*K+1)] with n hn big u
    exact excess_bound _ _ _ (weak_total (ell n) (σ n) hn hK (hs n) big u)
  · exact excess_limit ell σ hK hell hs cal

/-- Joint environment and score-noise L1 convergence, also in expectation. -/
theorem gaussian_crossover_mean (ell σ : (n : ℕ) → Fin n → ℝ) {K : ℝ} (hK : 0≤K)
    (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i, Real.exp (ell n i)=(n:ℝ)) :
    Tendsto (fun n : ℕ => ∫ u, (∑ i, |weakGate (ell n) (σ n) u i -
      Real.exp (ell n i+σ n i*u i-(σ n i)^2/2)/n|) ∂envLaw 1 n) atTop (𝓝 0) := by
  have H := (excess_mean_limit ell σ hK hell hs cal).const_mul 2
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0,extremeScale_atTop.eventually_gt_atTop (2*K+1)] with n hn big
  exact weak_tv_row hn (ell n) (σ n) (cal n) (weak_total (ell n) (σ n) hn hK (hs n) big)
/-- All deterministic capacity placements share the same mean-error bound, even
    if a different placement is selected for each system size. -/
theorem gaussian_capacity_risk_transfer (ell σ cap : (n : ℕ) → Fin n → ℝ) {K : ℝ} (hK : 0≤K)
    (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (cal : ∀ n, ∑ i, Real.exp (ell n i)=(n:ℝ)) :
    Tendsto (fun n : ℕ => (∫ u, (∑ i, max 0 (weakGate (ell n) (σ n) u i-cap n i)) ∂envLaw 1 n) -
      ∫ u, (∑ i, max 0 (Real.exp (ell n i+σ n i*u i-(σ n i)^2/2)/n-cap n i)) ∂envLaw 1 n) atTop (𝓝 0) := by
  let P := fun n (u : Fin n → ℝ) => weakGate (ell n) (σ n) u
  let Q := fun n (u : Fin n → ℝ) => oracleFrac (ell n) (σ n) u
  let D := fun n (u : Fin n → ℝ) => ∑ i, |P n u i-Q n u i|
  let A := fun n (u : Fin n → ℝ) => ∑ i, max 0 (P n u i-cap n i)
  let B := fun n (u : Fin n → ℝ) => ∑ i, max 0 (Q n u i-cap n i)
  have pi (n : ℕ) (i : Fin n) : Integrable (fun u => P n u i) (envLaw 1 n) :=
    (integrable_const (1:ℝ)).mono' (weak_meas _ _ i).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤P n u i from measureReal_nonneg)]; exact measureReal_le_one)
  have qi (n : ℕ) (i : Fin n) : Integrable (fun u => Q n u i) (envLaw 1 n) := (oracle_integral _ _ i).1
  have At (n : ℕ) : Integrable (A n) (envLaw 1 n) :=
    integrable_finsetSum _ (fun i _ => (integrable_const 0).sup ((pi n i).sub (integrable_const _)))
  have Bt (n : ℕ) : Integrable (B n) (envLaw 1 n) :=
    integrable_finsetSum _ (fun i _ => (integrable_const 0).sup ((qi n i).sub (integrable_const _)))
  have Dt (n : ℕ) : Integrable (D n) (envLaw 1 n) :=
    integrable_finsetSum _ (fun i _ => ((pi n i).sub (qi n i)).abs)
  have bound (n : ℕ) : |(∫ u,A n u ∂envLaw 1 n)-(∫ u,B n u ∂envLaw 1 n)|≤∫ u,D n u ∂envLaw 1 n := by
    rw [←integral_sub (At n) (Bt n),←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (Dt n)
    exact Eventually.of_forall fun u => (Real.norm_eq_abs _).le.trans (overload_lipschitz (P n u) (Q n u) (cap n))
  have lim : Tendsto (fun n => ∫ u,D n u ∂envLaw 1 n) atTop (𝓝 0) := gaussian_crossover_mean ell σ hK hell hs cal
  exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (bound n)) lim
end MoeStraggler
