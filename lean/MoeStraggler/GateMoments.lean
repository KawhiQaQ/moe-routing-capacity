module
public import MoeStraggler.GaussianPeak

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable def gateMoment (b : NNReal) (q : ℝ) (x : Environment) :=
  ∑ i, (conditionalWinner b x.2 i)^q

/-- Annealed exponential envelope for a Gaussian score, valid also for negative thresholds. -/
private theorem tail_tilt (v : NNReal) {t : ℝ} (ht : 0≤t) (y : ℝ) :
    normalTail v y ≤ Real.exp (-t*y+v*t^2/2) := by
  have h := measure_ge_le_exp_mul_mgf (X:=id) (μ:=gaussianReal 0 v) y ht (integrable_exp_mul_gaussianReal t)
  rw [mgf_id_gaussianReal,←Real.exp_add] at h
  apply (measureReal_mono (μ:=gaussianReal 0 v) (show Ioi y ⊆ {w | y ≤ id w} from fun _ hy => hy.le)).trans
  simpa using h

private theorem tilt_mean (a : NNReal) (t : ℝ) (n : ℕ) (hn : 1≤n) :
    (∫ u, (∑ i : Fin n, Real.exp (t*extremeScale n*u i)) ∂envLaw a n) =
      (n:ℝ)^(1+a*t^2) := by
  let f := fun y : ℝ => Real.exp (t*extremeScale n*y)
  have hi : Integrable f (gaussianReal 0 a) := integrable_exp_mul_gaussianReal _
  change (∫ u : Fin n → ℝ, ∑ i, f (u i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 a)) = _
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 a) (i:=i) hi)]
  have single (i : Fin n) : (∫ u : Fin n → ℝ, f (u i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 a)) =
      Real.exp (a*(t*extremeScale n)^2/2) := by
    rw [integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 a) hi.aestronglyMeasurable]
    change mgf id (gaussianReal 0 a) _ = _
    simp [mgf_id_gaussianReal]
  simp_rw [single]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.rpow_add (by positivity), Real.rpow_one,Real.rpow_def_of_pos (by positivity)]
  congr 2; rw [mul_pow,scale_sq hn]; ring

private theorem tilt_upper (a : NNReal) (t : ℝ) {e : ℝ} (he : 0<e) :
    ∀ᶠ x in typical a, ∑ i, Real.exp (t*extremeScale x.1*x.2 i) < (x.1:ℝ)^(1+a*t^2+e) := by
  apply (typical_iff _ _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (show Tendsto (fun n : ℕ => (n:ℝ)^(-e)) atTop (𝓝 0) from (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1] with n hn
  let U := (n:ℝ)^(1+a*t^2+e)
  have h := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw a n)
    (f:=fun u => ∑ i : Fin n, Real.exp (t*extremeScale n*u i))
    (Eventually.of_forall fun _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    (integrable_finsetSum _ (fun i _ => integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 a) (i:=i)
      (integrable_exp_mul_gaussianReal _))) U
  rw [tilt_mean a t n hn.le] at h
  simp only [not_lt]
  apply le_trans (b:=(n:ℝ)^(1+a*t^2)/U) ((le_div_iff₀ (show 0<U by dsimp [U]; positivity)).mpr (by linarith))
  dsimp [U]; rw [←Real.rpow_sub (by positivity)]; exact le_of_eq (by congr 1; ring)

private theorem power_sum_two {q x y : ℝ} (hq : 0<q) (hx : 0≤x) (hy : 0≤y) :
    (x+y)^q ≤ (2:ℝ)^q*(x^q+y^q) := by
  have h : x+y ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  apply (Real.rpow_le_rpow (add_nonneg hx hy) h hq.le).trans
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx q]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy q]

/-- Moment upper bound around an arbitrary exponential tilt. -/
private theorem moment_trial_upper {a b : NNReal} (hab : a+b=1) {q ξ t e : ℝ}
    (hq : 0<q) (hξ : 0<ξ) (hξ1 : ξ<1) (ht : 0≤t) (he : 0<e) :
    let z := 1-2*q*t*(1-ξ)+q*b*t^2 + a*(q*t)^2 + e
    ∀ᶠ x in typical a, gateMoment b q x ≤ ((2:ℝ)^q*2)*(x.1:ℝ)^z := by
  intro z
  let K := (1-z)/q
  filter_upwards [typical_winners hab hξ hξ1 K,tilt_upper a (q*t) he,(typical_size a).eventually_gt_atTop 1]
    with x hw htilt hn
  let B := extremeScale x.1
  let N : ℝ := x.1
  have hN : 0<N := by dsimp [N]; positivity
  have hB : 0≤B := Real.sqrt_nonneg _
  have hB2 : B^2 = 2*Real.log N := scale_sq hn.le
  let c := -2*q*t*(1-ξ)+q*b*t^2
  have row (i : Fin x.1) : (conditionalWinner b x.2 i)^q ≤
      (2:ℝ)^q*((N^c)*Real.exp ((q*t)*B*x.2 i)+N^(-K*q)) := by
    let tail := normalTail b ((1-ξ)*B-x.2 i)
    have ev := tail_tilt b (mul_nonneg ht hB) ((1-ξ)*B-x.2 i)
    have tpow := Real.rpow_le_rpow (show 0≤tail from measureReal_nonneg) ev hq.le
    rw [←Real.exp_mul] at tpow
    have fact : Real.exp ((-(t*B)*((1-ξ)*B-x.2 i)+b*(t*B)^2/2)*q)
        = N^c*Real.exp ((q*t)*B*x.2 i) := by
      rw [Real.rpow_def_of_pos hN,←Real.exp_add]
      congr 1; dsimp [c]
      linear_combination (norm := ring_nf) (-t*(1-ξ)+b*t^2/2)*q*hB2
    rw [fact] at tpow
    apply (Real.rpow_le_rpow (show 0≤conditionalWinner b x.2 i from measureReal_nonneg) (hw i).2 hq.le).trans
    apply (power_sum_two hq (show 0≤tail from measureReal_nonneg) (Real.rpow_nonneg hN.le _)).trans
    rw [←Real.rpow_mul hN.le]
    exact mul_le_mul_of_nonneg_left (add_le_add_left tpow _) (by positivity)
  have sum := sum_le_sum (s:=univ) (fun i _ => row i)
  simp only [←mul_sum, sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have err' : N*N^(-K*q) = N^z := by
    rw [mul_comm,←Real.rpow_add_one hN.ne']; congr 1; dsimp [K]; field_simp; ring
  have main : N^c * N^(1+a*(q*t)^2+e) = N^z := by rw [←Real.rpow_add hN]; congr 1; dsimp [c,z]; ring
  change gateMoment b q x ≤ (2:ℝ)^q * (N^c * (∑ i, Real.exp (q*t*B*x.2 i)) + N * N^(-K*q)) at sum
  rw [err'] at sum
  have hle := (mul_le_mul_of_nonneg_left htilt.le (Real.rpow_nonneg hN.le c)).trans_eq main
  exact sum.trans (by nlinarith [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) q)])

theorem gaussian_moment_upper {a b : NNReal} (hb : 0<b) (hab : a+b=1) {q y : ℝ} (hq : 0<q)
    (hy : 1-q/(b+q*a)<y) :
    ∀ᶠ x in typical a, gateMoment b q x < (x.1:ℝ)^y := by
  let t := 1/((b:ℝ)+q*a)
  let g := fun s : ℝ => 1-2*q*t*(1-s)+q*b*t^2+a*(q*t)^2+s
  have den : 0<(b:ℝ)+q*a := add_pos_of_pos_of_nonneg hb (mul_nonneg hq.le a.coe_nonneg)
  have eqn : g 0 = 1-q/(b+q*a) := by dsimp [g,t]; field_simp; ring
  have hnear : ∀ᶠ s in 𝓝[>] (0:ℝ), g s < y :=
    ((show Continuous g by dsimp [g]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (eqn.trans_lt hy))
  obtain ⟨ξ,⟨hy',hξ⟩,hξ1⟩ := (hnear.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))) |>.exists
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(y-g ξ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hy')).comp tendsto_natCast_atTop_atTop
  filter_upwards [moment_trial_upper hab hq hξ hξ1 (one_div_pos.mpr den).le hξ,
    (typical_size a).eventually (lim.eventually_gt_atTop ((2:ℝ)^q*2)),(typical_size a).eventually_gt_atTop 0]
    with x hu hh hn
  apply hu.trans_lt
  calc _ < (x.1:ℝ)^(y-g ξ)*(x.1:ℝ)^(g ξ) := mul_lt_mul_of_pos_right hh (by positivity)
       _ = _ := by rw [←Real.rpow_add (by positivity),sub_add_cancel]

end MoeStraggler
