module
public import MoeStraggler.NormalizedLognormal
public import MoeStraggler.WinnerRate

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Finset Set

theorem gaussian_abs_environment : ∀ᶠ x in typical 1, ∀ i, |x.2 i|≤2*extremeScale x.1 := by
  have upper := env_below (a:=1) (c:=2) (by norm_num) (by norm_num) (by norm_num)
  have refl : ∀ᶠ x in typical 1, ∀ i, -x.2 i≤2*extremeScale x.1 := by
    apply (typical_iff _ _).mpr
    apply ((typical_iff 1 _).mp upper).congr; intro n
    let f := fun u : Fin n → ℝ => fun i => -u i
    have pres : MeasurePreserving f (envLaw 1 n) (envLaw 1 n) := by
      refine ⟨by dsimp [f]; fun_prop,?_⟩
      change (Measure.pi _).map (fun (u : Fin n → ℝ) i => -u i) = _
      rw [show (fun (u : Fin n → ℝ) i => -u i) = fun u i => (fun t : ℝ => -t) (u i) from rfl,
        Measure.pi_map_pi (f:=fun _ : Fin n => fun t : ℝ => -t) (fun _ => by fun_prop)]
      simp [gaussianReal_map_neg,envLaw]
    let S := {u : Fin n → ℝ | ¬∀ i, u i ≤ 2*extremeScale n}
    have mS : MeasurableSet S := by
      rw [show S = (Set.univ.pi (fun _ : Fin n => Iic (2*extremeScale n)))ᶜ by ext u; simp [S,Set.pi]]
      exact (MeasurableSet.univ_pi (fun _ => measurableSet_Iic)).compl
    exact (pres.measureReal_preimage mS.nullMeasurableSet).symm
  filter_upwards [upper,refl] with x hi lo i
  exact abs_le.mpr ⟨by linarith [lo i],hi i⟩

/-- Heterogeneous independent lognormal loads self-average, uniformly under a
    bound on the weights and volatilities. The mean-one normalization is exact. -/
theorem oracle_average (w s : (n : ℕ) → Fin n → ℝ) {M : ℝ} (hM : 0≤M)
    (hw : ∀ n i, |w n i|≤M) (hs : ∀ n i, |s n i|≤M) (mean : ∀ n, ∑ i, w n i=(n:ℝ)) :
    Tendsto (fun x : Environment => totalLoad (w x.1) (s x.1) x.2 / x.1) (typical 1) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  apply (typical_iff _ _).mpr
  let K := M^2 * Real.exp (M^2)
  have cap (n : ℕ) (i : Fin n) : (w n i)^2*(Real.exp ((s n i)^2)-1)≤K := by
    have W := (abs_le.mp (hw n i)); have S := abs_le.mp (hs n i)
    apply mul_le_mul (sq_le_sq' W.1 W.2) (by linarith [Real.exp_le_exp.mpr (sq_le_sq' S.1 S.2)])
      (by linarith [Real.one_le_exp (sq_nonneg (s n i))]) (sq_nonneg M)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (show Tendsto (fun n : ℕ => (K/ε^2)/(n:ℝ)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let D := totalLoad (w n) (s n)
  have lp : MemLp D 2 (envLaw 1 n) := memLp_finsetSum univ (fun i _ =>
    (logload_moments (w n) (s n) i).1.comp_measurePreserving (measurePreserving_eval _ i))
  have cent := lp.sub (memLp_const (μ:=envLaw 1 n) (n:ℝ))
  have sq : Integrable (fun u => (D u-n)^2) (envLaw 1 n) :=
    (memLp_two_iff_integrable_sq cent.aestronglyMeasurable).mp cent
  have H := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw 1 n) (f:=fun u => (D u-n)^2)
    (Eventually.of_forall fun _ => sq_nonneg _) sq ((ε*n)^2)
  rw [show (∫ u, (D u-n)^2 ∂envLaw 1 n)=_ from total_load_squared_error _ _ (mean n)] at H
  have sumle := sum_le_sum (s:=univ) fun i _ => cap n i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumle
  have N : (0:ℝ)<n := Nat.cast_pos.mpr hn
  apply (measureReal_mono (μ:=envLaw 1 n) (s₂:={u | (ε*n)^2≤(D u-n)^2}) (by
    intro u hu; change ¬dist (D u/n) 1<ε at hu
    rw [Real.dist_eq,show D u/n-1=(D u-n)/n by field_simp,abs_div,abs_of_pos N] at hu
    change (ε*n)^2≤(D u-n)^2
    apply sq_le_sq.mpr
    rw [abs_of_pos (mul_pos he N)]; exact (le_div_iff₀ N).mp (le_of_not_gt hu))).trans
  apply (le_div_iff₀ N).mpr; apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*(((envLaw 1 n).real {u | (ε*n)^2≤(D u-n)^2}*n)*ε^2)≤n*K from
    by nlinarith [H.trans sumle]) N]

/-- A deterministic bound holds with high probability for the average exponential
    envelope, including the tails of the random environment. -/
theorem gaussian_abs_exp_average (s : ℝ) (_hs : 0 ≤ s) :
    ∃ M>0, ∀ᶠ x in typical 1, (∑ i, Real.exp (s*|x.2 i|)) ≤ M*x.1 := by
  let W := fun (n : ℕ) (_ : Fin n) => (1:ℝ)
  have one (t : ℝ) : Tendsto (fun x : Environment => totalLoad (W x.1) (fun _ => t) x.2 / x.1)
      (typical 1) (𝓝 1) :=
    oracle_average W (fun _ _ => t) (M:=1+|t|) (by positivity)
      (by intro n i; dsimp [W]; rw [abs_one]; linarith [abs_nonneg t])
      (by intro n i; linarith) (by simp [W])
  let k := Real.exp (s^2/2)
  refine ⟨4*k,by dsimp [k]; positivity,?_⟩
  filter_upwards [(one s).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (one (-s)).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),(typical_size 1).eventually_gt_atTop 0] with x h1 h2 hn
  have N : (0:ℝ)<x.1 := Nat.cast_pos.mpr hn
  have H (t : ℝ) : ∑ i, Real.exp (t*x.2 i) = Real.exp (t^2/2)*totalLoad (W x.1) (fun _ => t) x.2 := by
    unfold totalLoad; rw [mul_sum]; apply sum_congr rfl; intro i _
    simp only [logLoad,W,one_mul,←Real.exp_add]; congr 1; ring
  have cmp (i) : Real.exp (s*|x.2 i|) ≤ Real.exp (s*x.2 i)+Real.exp (-s*x.2 i) := by
    rcases le_total 0 (x.2 i) with hi|hi
    · rw [abs_of_nonneg hi]; linarith [Real.exp_pos (-s*x.2 i)]
    · rw [abs_of_nonpos hi,mul_neg,neg_mul]; linarith [Real.exp_pos (s*x.2 i)]
  apply (sum_le_sum (s:=univ) fun i _ => cmp i).trans; rw [sum_add_distrib,H,H,neg_sq]
  have A := (div_lt_iff₀ N).mp h1; have B := (div_lt_iff₀ N).mp h2
  change k*_+k*_≤4*k*x.1; nlinarith [mul_le_mul_of_nonneg_left A.le (Real.exp_pos (s^2/2)).le,
    mul_le_mul_of_nonneg_left B.le (Real.exp_pos (s^2/2)).le]
end MoeStraggler
