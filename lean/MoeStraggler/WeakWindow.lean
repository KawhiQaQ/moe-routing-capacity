module
public import MoeStraggler.WeakDensity
public import MoeStraggler.GaussianCounts

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private theorem std_cdf (m t : ℝ) {v : NNReal} (hv : 0<v) :
    (gaussianReal m v).real (Iic t)=(gaussianReal 0 1).real (Iic ((t-m)/Real.sqrt v)) := by
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hsq : (⟨s^2,sq_nonneg _⟩ : NNReal)=v := NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have scale : (gaussianReal 0 1).map (s*·) = gaussianReal 0 v := by rw [gaussianReal_map_const_mul,mul_one,mul_zero]; congr 1
  have shift : (gaussianReal 0 v).map (m+·) = gaussianReal m v := by simp [gaussianReal_map_const_add]
  rw [measureReal_def,←shift,←scale,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) measurableSet_Iic,measureReal_def]
  congr 2; ext x
  change m+s*x≤t ↔ x≤(t-m)/s
  rw [le_div_iff₀ hs]; constructor <;> intro h <;> nlinarith

/-- Conditional maximum lies in a vanishing-relative-width family of windows:
    for every fixed width and tolerance this is uniform over the indicated arrays. -/
theorem weak_window_mass {M δ ε : ℝ} (hM : 0≤M) (hδ : 0<δ) (hδ' : δ≤1/2) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m s : Fin n → ℝ, (∀ i, |m i|≤M ∧ |s i|≤M) →
      let L := extremeScale n
      let μ := fun i => gaussianReal (m i) (weakVariance L (s i))
      let D := Icc ((1-δ)*L) ((1+δ)*L)
      (∀ t∈D, ∀ i, 1-ε ≤ (μ i).real (Iic t)) ∧ 1-ε≤∑ i, bandWinner μ D i := by
  let a := 1-δ/2
  let b := 1+δ/2
  have ha : 0≤a := by dsimp [a]; linarith
  have ha' : a^2<(1:NNReal) := by dsimp [a]; nlinarith [mul_pos hδ (show 0<4-δ by linarith)]
  have hb : 0≤b := by dsimp [b]; linarith
  have hb' : (1:NNReal)<b^2 := by dsimp [b]; nlinarith [sq_nonneg δ]
  have low : Tendsto (fun n : ℕ => ((gaussianReal 0 1).real (Iic (a*extremeScale n)))^n) atTop (𝓝 0) := by
    simpa using max_cdf_superpolynomial (v:=1) (by norm_num) ha ha' 0
  have high := max_cdf_supercritical (v:=1) (by norm_num) hb hb'
  have single : Tendsto (fun n : ℕ => normalTail 1 ((1/4)*extremeScale n)) atTop (𝓝 0) := by
    have limit := normalTail_exponent (v:=1) (c:=1/4) (by norm_num) (by norm_num)
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/32)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [exponent_window (Eventually.of_forall fun n => normalTail_pos (v:=1) (by norm_num) _) limit
      (by norm_num : -(1:ℝ)< -(1/4:ℝ)^2/(1:NNReal)) (by norm_num : -(1/4:ℝ)^2/(1:NNReal)< -(1/32:ℝ))]
      with n h using h.2.le
  have vlim : Tendsto (fun L : ℝ => M^2/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have mlim : Tendsto (fun L : ℝ => M/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,extremeScale_atTop.eventually_gt_atTop 0,
    (vlim.comp extremeScale_atTop).eventually (gt_mem_nhds (by linarith : 0<δ/4)),
    (mlim.comp extremeScale_atTop).eventually (gt_mem_nhds (by linarith : 0<δ/4)),
    low.eventually (gt_mem_nhds (half_pos he)),high.eventually (gt_mem_nhds (half_pos he)),
    single.eventually (gt_mem_nhds he)] with n hn hL vs ms low' high' tail
  intro m s pars
  let L := extremeScale n
  let v := fun i => weakVariance L (s i)
  let μ := fun i => gaussianReal (m i) (v i)
  have Mle := (div_lt_iff₀ hL).mp (show M/L<δ/4 from ms)
  have sd (i) : 1-δ/4 ≤ Real.sqrt (v i) ∧ Real.sqrt (v i)≤1 := by
    have hs := abs_le.mp (pars i).2
    have sig := div_le_div_of_nonneg_right (sq_le_sq' hs.1 hs.2) (sq_nonneg L)
    have vv : 0≤1-(s i)^2/L^2 := by linarith [show M^2/L^2<δ/4 from vs]
    have coe : (v i:ℝ) = 1-(s i)^2/L^2 := Real.coe_toNNReal _ vv
    have v1 : (v i:ℝ)≤1 := by rw [coe]; linarith [div_nonneg (sq_nonneg (s i)) (sq_nonneg L)]
    exact ⟨(show 1-δ/4≤(v i:ℝ) by rw [coe]; linarith [show M^2/L^2<δ/4 from vs]).trans (Real.le_sqrt_self_iff.mpr v1),
      Real.sqrt_le_one.mpr v1⟩
  have pos (i) : 0 < v i := by
    have h : 0<Real.sqrt (v i) := by linarith [(sd i).1]
    exact Real.sqrt_pos.mp h
  have cmp (i) (t u : ℝ) : t-m i ≤ u*Real.sqrt (v i) →
      (μ i).real (Iic t) ≤ (gaussianReal 0 1).real (Iic u) := by
    intro H; rw [show (μ i).real (Iic t)=_ from std_cdf (m i) t (pos i)]
    exact measureReal_mono (Iic_subset_Iic.mpr ((div_le_iff₀ (Real.sqrt_pos.mpr (pos i))).mpr H))
  have rev (i) (t u : ℝ) : u*Real.sqrt (v i) ≤ t-m i →
      (gaussianReal 0 1).real (Iic u) ≤ (μ i).real (Iic t) := by
    intro H; rw [show (μ i).real (Iic t)=_ from std_cdf (m i) t (pos i)]
    exact measureReal_mono (Iic_subset_Iic.mpr ((le_div_iff₀ (Real.sqrt_pos.mpr (pos i))).mpr H))
  constructor
  · intro t ht i
    apply le_trans _ (rev i t ((1/4)*L) (by
      have h1 : (1-δ)*L ≤ t := ht.1
      have h2 := mul_le_mul_of_nonneg_left (sd i).2 (show 0≤1/4*L by positivity)
      have h3 := mul_le_mul_of_nonneg_right hδ' hL.le
      nlinarith [(abs_le.mp (pars i).1).2]))
    rw [normalTail_compl] at tail; linarith
  · have lowCut (i) : (μ i).real (Iic ((1-δ)*L)) ≤ (gaussianReal 0 1).real (Iic (a*L)) := by
      apply cmp
      have h := mul_le_mul_of_nonneg_left (sd i).1 (mul_nonneg ha hL.le)
      dsimp [a] at *; nlinarith [mul_nonneg (sq_nonneg δ) hL.le,(abs_le.mp (pars i).1).1]
    have hiCut (i) : (gaussianReal 0 1).real (Iic (b*L)) ≤ (μ i).real (Iic ((1+δ)*L)) := by
      apply rev
      have h := mul_le_mul_of_nonneg_left (sd i).2 (mul_nonneg hb hL.le)
      dsimp [b] at *; nlinarith [(abs_le.mp (pars i).1).2]
    have h1 := prod_le_prod₀ (s:=univ) (fun i _ => measureReal_nonneg) (fun i _ => lowCut i)
    have h2 := prod_le_prod₀ (s:=univ) (fun i _ => measureReal_nonneg) (fun i _ => hiCut i)
    simp only [prod_const,card_univ,Fintype.card_fin] at h1 h2
    have H := band_winner_mass hn μ (l:=(1-δ)*L) (h:=(1+δ)*L)
    change 1-ε≤∑ i, bandWinner μ _ i
    change ((gaussianReal 0 1).real (Iic (a*L)))^n < ε/2 at low'
    change 1-((gaussianReal 0 1).real (Iic (b*L)))^n < ε/2 at high'
    linarith
end MoeStraggler
