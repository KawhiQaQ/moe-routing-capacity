module
public import MoeStraggler.HazardComparison
public import MoeStraggler.WeakEnvironment
public import MoeStraggler.WeakWindow

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

/-- ell is the log weight. The score bias is ell/sqrt(2 log n), matching the simulator. -/
noncomputable def weakGate {n : ℕ} (ell σ u : Fin n → ℝ) :=
  heterogeneousWinner (fun i => (ell i+σ i*u i)/extremeScale n) (fun i => weakVariance (extremeScale n) (σ i))

private theorem variance_lower {L K s : ℝ} (hK : 0≤K) (hL : 2*K+1<L) (hs : |s|≤K) :
    1/2≤1-s^2/L^2 := by
  have Lpos : 0<L := by linarith
  have sq := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have big := pow_le_pow_left₀ (show 0≤2*K+1 by linarith) hL.le 2
  have h := (div_le_iff₀ (sq_pos_of_pos Lpos)).mpr (show s^2≤(1/2)*L^2 by nlinarith [sq_nonneg K])
  linarith

private theorem hazard_error {K U η L δ X s z t F : ℝ} (hK : 0≤K) (hU : 0≤U)
    (hη : 0<η) (hη' : η≤1/2) (hL : 0<L) (hv : 1/2≤1-s^2/L^2)
    (ht : |t-1|≤δ) (hd : δ≤1/2) (hX : |X| ≤ K+K*|z|)
    (hF : 1-η≤F) (hF' : F≤1)
    (local_approx : |z|≤U → |relativePDF L t X s - Real.exp (X-s^2/2)| ≤ η) :
    let D := Real.exp (X-s^2/2)
    let tail := 3*Real.exp (4*K)*Real.exp (-U)*Real.exp ((4*K+1)*|z|)
    |relativePDF L t X s - D*F| ≤ (2*(η+tail+η*D))*F := by
  intro D tail
  let R := relativePDF L t X s
  have Dpos : 0<D := Real.exp_pos _
  have Rpos : 0≤R := div_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)
  have Tpos : 0≤tail := by dsimp [tail]; positivity
  have diff : |R-D|≤η+tail := by
    by_cases H : |z|≤U
    · linarith [local_approx H]
    · have absT : |t|≤2 := abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
      have eR := weak_pdf_envelope (x:=X) hL hv absT
      have eD : D ≤ Real.exp (4*|X|) := Real.exp_le_exp.mpr (by linarith [sq_nonneg s,le_abs_self X,abs_nonneg X])
      have exp' : Real.exp (4*|X|) ≤ Real.exp (4*K)*Real.exp (-U)*Real.exp ((4*K+1)*|z|) := by
        rw [←Real.exp_add,←Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [lt_of_not_ge H]
      have := abs_sub_le (R) 0 D
      rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg Rpos,abs_of_pos Dpos] at this
      change R≤_ at eR; dsimp [tail]; linarith
  have triang := abs_sub_le R D (D*F)
  have miss : |D-D*F|≤η*D := by
    rw [abs_of_nonneg (by nlinarith [mul_nonneg Dpos.le (sub_nonneg.mpr hF')])]
    nlinarith [mul_le_mul_of_nonneg_left hF Dpos.le]
  change |R-D*F| ≤ _
  nlinarith [mul_nonneg (show 0≤η+tail+η*D by positivity) (show 0≤2*F-1 by linarith)]

/-- The critical Gaussian argmax to lognormal crossover in L1 over experts,
    in probability over the independent shared environment. Arbitrary triangular
    arrays of uniformly bounded log weights and volatility scales are admitted. -/
theorem gaussian_lognormal_crossover (ell σ : (n : ℕ) → Fin n → ℝ) {K : ℝ} (hK : 0≤K)
    (hell : ∀ n i, |ell n i|≤K) (hs : ∀ n i, |σ n i|≤K)
    (calibration : ∀ n, ∑ i, Real.exp (ell n i)=(n:ℝ)) :
    Tendsto (fun x : Environment => ∑ i,
      |weakGate (ell x.1) (σ x.1) x.2 i -
        Real.exp (ell x.1 i+σ x.1 i*x.2 i-(σ x.1 i)^2/2)/x.1|) (typical 1) (𝓝 0) := by
  let w := fun (n : ℕ) (i : Fin n) => Real.exp (ell n i)
  have wbound (n i) : |w n i| ≤ max K (Real.exp K) :=
    by rw [abs_of_pos (Real.exp_pos _)]; exact (Real.exp_le_exp.mpr ((le_abs_self _).trans (hell n i))).trans (le_max_right _ _)
  have normed := oracle_average w σ (M:=max K (Real.exp K)) (hK.trans (le_max_left _ _)) wbound
    (fun n i => (hs n i).trans (le_max_left _ _)) calibration
  apply Metric.tendsto_nhds.mpr; intro ε he
  let η := min (1/128:ℝ) (ε/200)
  have eta : 0<η := lt_min (by norm_num) (by positivity)
  have eta1 : η≤1/128 := min_le_left _ _
  obtain ⟨M,hM,avg⟩ := gaussian_abs_exp_average (4*K+1) (by linarith)
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (3*Real.exp (4*K)*M)
  obtain ⟨U,hU,small⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (decay.eventually (gt_mem_nhds (by simpa using eta : (3*Real.exp (4*K)*M)*0<η)))).exists
  let P := K+K*U
  have hP : K≤P := by dsimp [P]; nlinarith [mul_nonneg hK hU.le]
  obtain ⟨δ,hd,hd',loc⟩ := weak_pdf_local (K:=P) (hK.trans hP) eta
  have win := weak_window_mass (M:=3*K+1) (by linarith) hd hd' eta
  have nrate := normed.eventually (Metric.ball_mem_nhds _ eta)
  filter_upwards [gaussian_abs_environment,avg,(typical_size 1).eventually win,
    (extremeScale_atTop.comp (typical_size 1)).eventually loc,
    (extremeScale_atTop.comp (typical_size 1)).eventually_gt_atTop (2*K+2),
    (typical_size 1).eventually_gt_atTop 0,nrate] with x bound av win' loc' big hn norm
  let n := x.1
  let L := extremeScale n
  let shift := fun i : Fin n => ell n i+σ n i*x.2 i
  let v := fun i : Fin n => weakVariance L (σ n i)
  let μ := fun i : Fin n => gaussianReal (shift i/L) (v i)
  let D := fun i : Fin n => Real.exp (shift i-(σ n i)^2/2)
  let tail := fun i : Fin n => 3*Real.exp (4*K)*Real.exp (-U)*Real.exp ((4*K+1)*|x.2 i|)
  let E := fun i : Fin n => 2*(η+tail i+η*D i)
  let W := Icc ((1-δ)*L) ((1+δ)*L)
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  change 2*K+2<L at big
  have Llarge : 2*K+1<L := by linarith
  have Lpos : 0<L := by linarith
  have vhalf (i) := variance_lower hK Llarge (hs n i)
  have vpos (i) : 0<v i := Real.toNNReal_pos.mpr (by linarith [vhalf i])
  have sh (i) : |shift i| ≤ K+K*|x.2 i| := (abs_add_le ..).trans
    (by rw [abs_mul]; exact add_le_add (hell n i) (mul_le_mul_of_nonneg_right (hs n i) (abs_nonneg _)))
  have pars (i : Fin n) : |shift i/L|≤3*K+1 ∧ |σ n i|≤3*K+1 := by
    rw [abs_div,abs_of_pos Lpos]; constructor
    · apply (div_le_iff₀ Lpos).mpr
      have hu : |x.2 i|≤2*L := bound i
      nlinarith [sh i,mul_le_mul_of_nonneg_left hu hK,mul_nonneg hK (show 0≤L-1 by linarith)]
    · linarith [hs n i]
  obtain ⟨cdf,bmass⟩ := win' (fun i => shift i/L) (σ n) pars
  have pred (i : Fin n) : logLoad (w n) (σ n) i (x.2 i)=D i := by
    dsimp [logLoad,w,D,shift]; rw [←Real.exp_add]; congr 1; ring
  have sumQ : |(∑ i, D i/n)-1|≤η := by
    change dist (totalLoad (w n) (σ n) x.2 / n) 1 < η at norm
    rw [Real.dist_eq,totalLoad] at norm; simp_rw [pred] at norm; rw [←sum_div]; exact norm.le
  have bnd (i : Fin n) (t : ℝ) (ht : t∈W) :
      |gaussianPDFReal (shift i/L) (v i) t / gaussianPDFReal 0 1 t -
        D i*(μ i).real (Iic t)| ≤ E i*(μ i).real (Iic t) := by
    let u := t/L
    have eqn : u*L=t := div_mul_cancel₀ _ Lpos.ne'
    have slope : |u-1|≤δ := by
      apply abs_le.mpr; constructor
      · apply le_sub_iff_add_le.mpr; apply (le_div_iff₀ Lpos).mpr; linarith [ht.1]
      · apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ Lpos).mpr; linarith [ht.2]
    have near (hz : |x.2 i|≤U) := loc' u (shift i) (σ n i) slope
      ((sh i).trans (add_le_add_right (mul_le_mul_of_nonneg_left hz hK) K)) ((hs n i).trans hP)
    have H := hazard_error hK hU.le eta (by linarith : η≤1/2) Lpos (vhalf i) slope hd' (sh i)
      (cdf t ht i) (measureReal_le_one (μ:=μ i) (s:=Iic t)) near
    simpa only [relativePDF,eqn] using H
  obtain ⟨Apos,haz⟩ := window_hazard_comparison (fun i => shift i/L) v vpos W measurableSet_Icc D E bnd
  let A := windowReference μ W
  let p := weakGate (ell n) (σ n) x.2
  let b := bandWinner μ W
  have tailSum : ∑ i, tail i/n ≤ η := by
    rw [←sum_div]; apply (div_le_iff₀ npos).mpr
    dsimp only [tail]; rw [←mul_sum]
    have nn : 0≤3*Real.exp (4*K)*Real.exp (-U) := by positivity
    change 3*Real.exp (4*K)*M*Real.exp (-U)<η at small
    have H := mul_le_mul_of_nonneg_left av nn
    have J := mul_le_mul_of_nonneg_right small.le npos.le
    change _≤η*(n:ℝ); change _ ≤ _*((M*(n:ℝ))) at H; linarith
  have errorSum : ∑ i, E i/n≤8*η := by
    have Q := (abs_le.mp sumQ).2
    have eqn : ∑ i, E i/n = 2*(η+∑ i, tail i/n+η*∑ i, D i/n) := by
      dsimp only [E]; simp only [add_div,mul_div_assoc,mul_add,sum_add_distrib,←mul_sum]
      simp [sum_const,nsmul_eq_mul]; field_simp [npos.ne']
    rw [eqn]
    nlinarith [mul_le_mul_of_nonneg_left (show ∑ i, D i/n ≤ 2 by linarith) eta.le]
  have cmp (i) : |b i-(n*A)*(D i/n)|≤(n*A)*(E i/n) := by
    have H := haz i; change |b i-D i*A|≤E i*A at H
    have cancel (e : ℝ) : (n*A)*(e/n)=e*A := by field_simp [npos.ne']
    rwa [cancel,cancel]
  have certified := normalized_window_error p b (fun i => D i/n) (fun i => E i/n) (A:=n*A) (η:=8*η)
    (mul_nonneg npos.le Apos) (by positivity) (by linarith)
    (heterogeneous_winner_total hn _ v vpos) (fun i => div_nonneg (Real.exp_pos _).le npos.le)
    (fun i => band_winner_le _ v i W) (by change _≤∑ i,bandWinner μ W i; linarith)
    (sumQ.trans (by linarith)) errorSum cmp
  change dist (∑ i, |p i - D i/n|) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
  exact certified.trans_lt (by linarith [show η≤ε/200 from min_le_right _ _])
end MoeStraggler
