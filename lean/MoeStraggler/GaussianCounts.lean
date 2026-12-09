module
public import MoeStraggler.Typical
public import MoeStraggler.CapacityLimit

@[expose] public section
namespace MoeStraggler
open Filter Topology MeasureTheory ProbabilityTheory Set

theorem normalTail_pos {v : NNReal} (hv : 0<v) (x : ℝ) : 0 < normalTail v x := by
  have h := normalTail_bounds hv (le_max_left 0 x)
  exact ((gaussianPDFReal_pos _ _ _ hv.ne').trans_le h.1).trans_le
    (measureReal_mono (fun _ h => (le_max_right 0 x).trans_lt h))

theorem mean_hits_exponent {v : NNReal} (hv : 0<v) {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => Real.log (n*normalTail v (c*extremeScale n))/Real.log n)
      atTop (𝓝 (1-c^2/v)) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (normalTail_exponent hv hc)
  rw [show 1-c^2/(v:ℝ) = 1+(-c^2/(v:ℝ)) by ring]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hp := normalTail_pos hv (c*extremeScale n)
  rw [Real.log_mul (by positivity) hp.ne',add_div,div_self (Real.log_pos hn').ne']

theorem positive_exponent_diverges {F : ℕ → ℝ} {z : ℝ} (hz : 0 < z)
    (hp : ∀ᶠ n in atTop, 0<F n)
    (lim : Tendsto (fun n : ℕ => Real.log (F n)/Real.log n) atTop (𝓝 z)) :
    Tendsto F atTop atTop := by
  apply tendsto_atTop_mono' _ _ ((tendsto_rpow_atTop (half_pos hz)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [exponent_window hp lim (half_lt_self hz) (lt_add_one z)] with n h
  exact h.1.le

theorem hits_exponent {v : NNReal} (hv : 0<v) {c : ℝ} (hc : 0≤c) (hc' : c^2<v) :
    Tendsto (fun x : Environment => Real.log (hits (c*extremeScale x.1) x.2)/Real.log x.1)
      (typical v) (𝓝 (1-c^2/v)) := by
  let F := fun n : ℕ => n*normalTail v (c*extremeScale n)
  have lim := mean_hits_exponent hv hc
  have pos : ∀ᶠ n in atTop, 0<F n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (normalTail_pos hv _)
  have hz : 0 < 1-c^2/v := by rw [sub_pos,div_lt_one (show 0<(v:ℝ) from hv)]; exact hc'
  have bounds := gaussian_hits_concentrate (positive_exponent_diverges hz pos lim)
  have side (d : ℝ) (hd : 0<d) :
      Tendsto (fun n : ℕ => Real.log (d*F n)/Real.log n) atTop (𝓝 (1-c^2/v)) :=
    constant_factor_limit hd hd pos (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩) lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((side (1/2) (by norm_num)).comp (typical_size v))
    ((side 2 (by norm_num)).comp (typical_size v))
  · filter_upwards [bounds,(typical_size v).eventually pos,(typical_size v).eventually_gt_atTop 1] with x h hF hn
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hn.le))
    exact Real.log_le_log (mul_pos (by norm_num) hF) (by simpa [F,one_div,div_eq_inv_mul] using h.1)
  · filter_upwards [bounds,(typical_size v).eventually pos,(typical_size v).eventually_gt_atTop 1] with x h hF hn
    exact div_le_div_of_nonneg_right (Real.log_le_log ((half_pos hF).trans_le h.1) h.2)
      (Real.log_nonneg (by exact_mod_cast hn.le))

/-- Quenched product-CDF at a subcritical threshold decays faster than every power. -/
theorem max_cdf_superpolynomial {v : NNReal} (hv : 0<v) {c : ℝ} (hc : 0≤c)
    (hc' : c^2<v) (K : ℝ) :
    Tendsto (fun n : ℕ => ((gaussianReal 0 v).real (Iic (c*extremeScale n)))^n /
      (n:ℝ)^(-K)) atTop (𝓝 0) := by
  let z := 1-c^2/(v:ℝ)
  have hz : 0 < z := sub_pos.mpr ((div_lt_one (show 0<(v:ℝ) from hv)).mpr hc')
  let F := fun n : ℕ => n*normalTail v (c*extremeScale n)
  have hp : ∀ᶠ n in atTop, 0<F n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (normalTail_pos hv _)
  have hl := exponent_window hp (mean_hits_exponent hv hc) (half_lt_self hz) (lt_add_one z)
  have ratio : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)^(z/2)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (half_pos hz)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have under : ∀ᶠ n : ℕ in atTop, (K+1)*Real.log n ≤ (n:ℝ)^(z/2) := by
    have h := (ratio.const_mul (K+1)).eventually (gt_mem_nhds (by simp : (K+1)*0 < 1))
    filter_upwards [h,eventually_gt_atTop 0] with n hh hn
    change (K+1)*(Real.log n/(n:ℝ)^(z/2))<1 at hh
    rw [←mul_div_assoc,div_lt_one (by positivity)] at hh
    exact hh.le
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (by positivity) _)) _
    (show Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) from tendsto_natCast_atTop_atTop.inv_tendsto_atTop)
  filter_upwards [under,hl,eventually_gt_atTop 1] with n hU hL hn
  let t := c*extremeScale n
  have hbase : (gaussianReal 0 v).real (Iic t) = 1-normalTail v t := by rw [normalTail_compl]; ring
  have hpow := pow_le_pow_left₀ (measureReal_nonneg (μ:=gaussianReal 0 v) (s:=Iic t))
    (hbase.le.trans (Real.one_sub_le_exp_neg _)) n
  rw [←Real.exp_nat_mul] at hpow
  have hF : (K+1)*Real.log n ≤ F n := hU.trans hL.1.le
  have hn' : 0<(n:ℝ) := by positivity
  calc _ ≤ Real.exp (n*(-normalTail v t))/(n:ℝ)^(-K) := div_le_div_of_nonneg_right hpow (by positivity)
       _ ≤ Real.exp (-((K+1)*Real.log n))/(n:ℝ)^(-K) := by
             apply div_le_div_of_nonneg_right _ (by positivity); apply Real.exp_le_exp.mpr
             dsimp [F] at hF; dsimp [t]; linarith
       _ = _ := by
             rw [Real.rpow_def_of_pos hn',←Real.exp_sub,show -((K+1)*Real.log n)-Real.log n * -K = -Real.log n by ring,
               Real.exp_neg,Real.exp_log hn']

theorem max_cdf_supercritical {v : NNReal} (hv : 0<v) {c : ℝ} (hc : 0≤c) (hc' : (v:ℝ)<c^2) :
    Tendsto (fun n : ℕ => 1-((gaussianReal 0 v).real (Iic (c*extremeScale n)))^n) atTop (𝓝 0) := by
  let z := 1-c^2/(v:ℝ)
  have hz : z < 0 := sub_neg.mpr ((one_lt_div (show 0<(v:ℝ) from hv)).mpr hc')
  have hp : ∀ᶠ n : ℕ in atTop, 0<n*normalTail v (c*extremeScale n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (normalTail_pos hv _)
  have h := exponent_window hp (mean_hits_exponent hv hc) (sub_lt_self z zero_lt_one) (by dsimp [z] at hz ⊢; linarith : z<z/2)
  have decay : Tendsto (fun n : ℕ => (n:ℝ)^(z/2)) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ => x^(z/2)) ∘ (fun n : ℕ => (n:ℝ))) atTop (𝓝 0)
    apply Tendsto.comp _ tendsto_natCast_atTop_atTop
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(z/2))
  have hP (t : ℝ) : (gaussianReal 0 v).real (Iic t) ≤ 1 := by
    simpa [measureReal_def] using measureReal_mono (μ:=gaussianReal 0 v) (subset_univ (Iic t))
  apply squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (pow_le_one₀ measureReal_nonneg (hP _))) _ decay
  filter_upwards [h] with n hn
  apply le_trans _ hn.2.le
  rw [normalTail_compl]
  have bern := one_add_mul_sub_le_pow (a:=(gaussianReal 0 v).real (Iic (c*extremeScale n))) ((by norm_num : (-1:ℝ) ≤ 0).trans measureReal_nonneg) n
  ring_nf at bern ⊢; linarith

end MoeStraggler
