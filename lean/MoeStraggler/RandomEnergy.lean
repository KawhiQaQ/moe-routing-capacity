module
public import MoeStraggler.GaussianCounts

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory

noncomputable def remPartition (τ : ℝ) {n : ℕ} (u : Fin n → ℝ) :=
  ∑ i, Real.exp (τ*extremeScale n*u i)

noncomputable def remFree (τ : ℝ) := if τ≤1 then 1+τ^2 else 2*τ

private theorem annealed (n : ℕ) (hn : 1≤n) (t : ℝ) :
    (∫ u, remPartition t u ∂envLaw 1 n) = (n:ℝ)^(1+t^2) := by
  let f := fun y : ℝ => Real.exp (t*extremeScale n*y)
  have hi : Integrable f (gaussianReal 0 1) := integrable_exp_mul_gaussianReal _
  change (∫ u : Fin n → ℝ, ∑ i, f (u i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (i:=i) hi)]
  have single (i : Fin n) : (∫ u : Fin n → ℝ, f (u i) ∂envLaw 1 n) = Real.exp ((t*extremeScale n)^2/2) := by
    change (∫ u : Fin n → ℝ, f (u i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
    rw [integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) hi.aestronglyMeasurable]
    change mgf id (gaussianReal 0 1) _ = _
    simp [mgf_id_gaussianReal]
  change (∑ i : Fin n, ∫ u : Fin n → ℝ, f (u i) ∂envLaw 1 n) = _
  simp_rw [single]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.rpow_add (by positivity), Real.rpow_one,Real.rpow_def_of_pos (by positivity)]
  congr 2; rw [mul_pow,scale_sq hn]; ring

private theorem moment_domination {n : ℕ} (τ : ℝ) {s : ℝ} (hs : 0<s) (hs1 : s≤1) (u : Fin n → ℝ) :
    (remPartition τ u)^s ≤ remPartition (s*τ) u := by
  let f := fun i => Real.exp (τ*extremeScale n*u i)
  have sub (S : Finset (Fin n)) : (∑ i ∈ S, f i)^s ≤ ∑ i ∈ S, (f i)^s := by
    induction S using Finset.induction_on with
    | empty => simp [Real.zero_rpow hs.ne']
    | insert i S hi ih =>
      simp only [sum_insert hi]
      exact (Real.rpow_add_le_add_rpow (Real.exp_pos _).le
        (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hs.le hs1).trans (add_le_add_right ih _)
  apply (sub univ).trans_eq
  apply sum_congr rfl; intro i _
  dsimp [f]; rw [←Real.exp_mul]; congr 1; ring

private theorem rem_upper {τ s y : ℝ} (hs : 0<s) (hs1 : s≤1) (hy : 1+(s*τ)^2<s*y) :
    ∀ᶠ x in typical 1, remPartition τ x.2 < (x.1:ℝ)^y := by
  apply (typical_iff _ _).mpr
  let z := 1+(s*τ)^2-s*y
  have hz : 0 < -z := by dsimp [z]; linarith
  have hzlim : Tendsto (fun n : ℕ => (n:ℝ)^z) atTop (𝓝 0) := by
    apply Tendsto.comp (g:=fun t : ℝ => t^z) _ tendsto_natCast_atTop_atTop
    simpa only [neg_neg] using tendsto_rpow_neg_atTop hz
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hzlim
  filter_upwards [eventually_gt_atTop 1] with n hn
  let m := (n:ℝ)^(y*s)
  have hN : 0<(n:ℝ) := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hN _
  have bound := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw 1 n) (f:=remPartition (s*τ))
    (Eventually.of_forall fun u => sum_nonneg (s:=univ) (fun _ _ => (Real.exp_pos _).le))
    (integrable_finsetSum _ (fun i _ => integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (i:=i)
      (integrable_exp_mul_gaussianReal (s*τ*extremeScale n)))) m
  rw [annealed n hn.le] at bound
  apply (measureReal_mono (show {u : Fin n → ℝ | ¬remPartition τ u < (n:ℝ)^y} ⊆
      {u | m ≤ remPartition (s*τ) u} by
    intro u hu; change m ≤ _
    rw [show m = ((n:ℝ)^y)^s by exact Real.rpow_mul hN.le _ _]
    exact (Real.rpow_le_rpow (by positivity) (le_of_not_gt hu) hs.le).trans (moment_domination τ hs hs1 u))).trans
  calc _ ≤ (n:ℝ)^(1+(s*τ)^2)/m := (le_div_iff₀ hm).mpr (by linarith)
       _ = _ := by dsimp [m,z]; rw [←Real.rpow_sub hN]; congr 1; ring

private theorem lower_from_hits {τ c y : ℝ} (ht : 0≤τ) (hc : 0≤c) (hc1 : c<1)
    (hy : y < 1-c^2+2*τ*c) : ∀ᶠ x in typical 1, y < Real.log (remPartition τ x.2)/Real.log x.1 := by
  let L := fun x : Environment => Real.log (hits (c*extremeScale x.1) x.2)/Real.log x.1
  have lim : Tendsto L (typical 1) (𝓝 (1-c^2)) := by
    simpa [L] using hits_exponent (v:=1) (by norm_num) hc (by norm_num only [NNReal.coe_one]; nlinarith [mul_pos (sub_pos.mpr hc1) (by linarith : 0<1+c)])
  have hz : 0 < 1-c^2 := by nlinarith [sq_lt_sq' (by linarith : -1<c) hc1]
  filter_upwards [lim.eventually (lt_mem_nhds (by linarith : y-2*τ*c<1-c^2)),
    lim.eventually (lt_mem_nhds hz),(typical_size 1).eventually_gt_atTop 1] with x hh hpos hn
  let H := hits (c*extremeScale x.1) x.2
  have hL : 0 < Real.log x.1 := Real.log_pos (by exact_mod_cast hn)
  have hH : 0 < H := by
    rcases eq_or_lt_of_le (show 0≤H from sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) with h|h
    · change 0 < Real.log H / _ at hpos; simp [←h] at hpos
    · exact h
  let b := extremeScale x.1
  have hb : 0≤b := Real.sqrt_nonneg _
  have base : H*Real.exp (τ*b*(c*b)) ≤ remPartition τ x.2 := by
    unfold H hits; rw [sum_mul]; apply sum_le_sum; intro i _
    change (Set.Ioi (c*b)).indicator (fun _ => (1:ℝ)) (x.2 i) * Real.exp _ ≤ _
    by_cases hi : c*b<x.2 i
    · simp only [Set.indicator_of_mem (show x.2 i ∈ Set.Ioi (c*b) from hi),one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le (mul_nonneg ht hb))
    · simp only [Set.indicator_of_notMem (show x.2 i ∉ Set.Ioi (c*b) from hi),zero_mul]; exact (Real.exp_pos _).le
  have hcmp := div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hH (Real.exp_pos _)) base) hL.le
  rw [Real.log_mul hH.ne' (Real.exp_pos _).ne',Real.log_exp,add_div] at hcmp
  have he : τ*b*(c*b)/Real.log x.1 = 2*τ*c := by
    apply (div_eq_iff hL.ne').mpr
    have hb2 : b^2 = 2*Real.log x.1 := scale_sq hn.le
    linear_combination τ*c*hb2
  rw [he] at hcmp
  change y-2*τ*c < Real.log H / Real.log x.1 at hh
  linarith

/-- IID Gaussian REM partition function, in probability, including the glass point. -/
theorem rem_free_energy {τ : ℝ} (ht : 0≤τ) :
    Tendsto (fun x : Environment => Real.log (remPartition τ x.2)/Real.log x.1)
      (typical 1) (𝓝 (remFree τ)) := by
  apply tendsto_order.mpr; constructor
  · intro y hy
    by_cases ht1 : τ<1
    · apply lower_from_hits ht ht ht1
      rw [remFree,ite_eq_left_iff.mpr (fun h => False.elim (h ht1.le))] at hy; linarith
    · have hτ : 1≤τ := le_of_not_gt ht1
      have hfree : remFree τ = 2*τ := by
        rcases eq_or_lt_of_le hτ with h|h
        · simp [←h,remFree]; norm_num
        · simp [remFree,not_le.mpr h]
      rw [hfree] at hy
      let g := fun c : ℝ => 1-c^2+2*τ*c
      have cont : Continuous g := by dsimp [g]; fun_prop
      have hnear : ∀ᶠ c in 𝓝[<] (1:ℝ), y<g c :=
        (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa [g] using hy))
      obtain ⟨c,hc,hy'⟩ := (hnear.and (self_mem_nhdsWithin (s:=Set.Iio (1:ℝ)))).and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))) |>.exists
      exact lower_from_hits ht hy'.le hc.2 hc.1
  · intro y hy
    have bound : ∀ᶠ x in typical 1, remPartition τ x.2 < (x.1:ℝ)^y := by
      by_cases ht1 : τ≤1
      · apply rem_upper (s:=1) (by norm_num) le_rfl; simpa [remFree,ht1] using hy
      · have ht' : 0 < τ := by linarith
        apply rem_upper (s:=1/τ) (by positivity) ((div_le_one ht').mpr (by linarith))
        rw [one_div_mul_cancel ht'.ne',one_pow,one_div,←div_eq_inv_mul]
        simp [remFree,ht1] at hy
        apply (lt_div_iff₀ ht').mpr; linarith
    filter_upwards [bound,(typical_size 1).eventually_gt_atTop 1] with x hx hn
    have : Nonempty (Fin x.1) := Fin.pos_iff_nonempty.mp (by omega)
    have pos : 0<remPartition τ x.2 := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    have hN : (1:ℝ)<x.1 := by exact_mod_cast hn
    apply (div_lt_iff₀ (Real.log_pos hN)).mpr
    simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log pos hx

end MoeStraggler
