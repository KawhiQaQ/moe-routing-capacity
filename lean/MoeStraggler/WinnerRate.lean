module
public import MoeStraggler.GaussianCounts

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

private theorem cdf_box (n : ℕ) (a : NNReal) (h : ℝ) :
    (envLaw a n).real {u | ∀ i, u i ≤ h} = ((gaussianReal 0 a).real (Iic h))^n := by
  have eqn : {u : Fin n → ℝ | ∀ i, u i ≤ h} = Set.univ.pi (fun _ => Iic h) := by ext; simp only [Set.mem_ofPred_eq,Set.mem_univ_pi,Set.mem_Iic]
  rw [eqn,measureReal_def,envLaw,Measure.pi_pi]; simp [measureReal_def]

theorem env_below {a : NNReal} (ha : 0<a) {c : ℝ} (hc : 0≤c) (hs : (a:ℝ)<c^2) :
    ∀ᶠ x in typical a, ∀ i, x.2 i ≤ c*extremeScale x.1 := by
  apply (typical_iff _ _).mpr
  apply (max_cdf_supercritical ha hc hs).congr
  intro n
  rw [←cdf_box n a,show {u : Fin n → ℝ | ¬∀ i, u i≤c*extremeScale n} =
    {u : Fin n → ℝ | ∀ i, u i≤c*extremeScale n}ᶜ from rfl,measureReal_compl (by measurability)]
  simp [measureReal_def]

theorem env_above {a : NNReal} (ha : 0<a) {c : ℝ} (hc : 0≤c) (hs : c^2<a) :
    ∀ᶠ x in typical a, ∃ i, c*extremeScale x.1 < x.2 i := by
  apply (typical_iff _ _).mpr
  have h := max_cdf_superpolynomial ha hc hs 0
  simp only [neg_zero,Real.rpow_zero,div_one] at h
  apply h.congr; intro n
  rw [←cdf_box n a]
  congr 1; ext u; simp

/-- The finite all-winners certificate holds with probability approaching one
    at a relative threshold displacement ξ. Context and noise variances sum to one. -/
theorem typical_winners {a b : NNReal} (hab : a+b=1) {ξ : ℝ} (hx : 0<ξ) (hx1 : ξ<1) (K : ℝ) :
    ∀ᶠ x in typical a, ∀ i,
      (1/2:ℝ)*normalTail b ((1+ξ)*extremeScale x.1-x.2 i) ≤ conditionalWinner b x.2 i ∧
      conditionalWinner b x.2 i ≤ normalTail b ((1-ξ)*extremeScale x.1-x.2 i)+(x.1:ℝ)^(-K) := by
  apply (typical_iff _ _).mpr
  have h1 := max_cdf_superpolynomial (v:=1) (by norm_num) (sub_nonneg.mpr hx1.le)
    (show (1-ξ)^2 < ((1:NNReal):ℝ) by norm_num only [NNReal.coe_one]; nlinarith [mul_pos hx (by linarith : 0<2-ξ)]) K
  have h2 := max_cdf_supercritical (v:=1) (by norm_num) (by linarith : 0≤1+ξ)
    (show ((1:NNReal):ℝ) < (1+ξ)^2 by norm_num only [NNReal.coe_one]; nlinarith [sq_nonneg ξ])
  have bound := h1.add (h2.div_const (1/2))
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (by simpa only [zero_div,add_zero] using bound)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := gaussian_all_winners (ι:=Fin n) a b ((1-ξ)*extremeScale n) ((1+ξ)*extremeScale n)
    ((n:ℝ)^(-K)) (1/2) (by positivity) (by norm_num)
  simp only [hab,Fintype.card_fin,show (1:ℝ)-1/2=1/2 by norm_num,←normalTail_compl] at h
  apply le_trans _ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u hu
  change ¬∀ i, _ ∧ _ at hu
  push Not at hu
  obtain ⟨i,h⟩ := hu
  exact ⟨i,or_iff_not_imp_left.mpr (fun hn => h (le_of_not_gt hn))⟩

private theorem tail_mono (v : NNReal) : Antitone (normalTail v) :=
  fun _ _ h => measureReal_mono (fun _ hy => h.trans_lt hy)

/-- Pointwise lower rate simultaneously for every expert above a context threshold. -/
theorem hot_winner_lower {a b : NNReal} (hb : 0<b) (hab : a+b=1) {c y : ℝ}
    (hc : c<1) (hy : y < -(1-c)^2/b) :
    ∀ᶠ x in typical a, ∀ i, c*extremeScale x.1 ≤ x.2 i → (x.1:ℝ)^y < conditionalWinner b x.2 i := by
  let f := fun t : ℝ => -(1+t-c)^2/(b:ℝ)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), y < f t :=
    ((show Continuous f by dsimp [f]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simpa [f] using hy))
  obtain ⟨ξ,⟨hy',hξ⟩,hξ1⟩ := (near.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))) |>.exists
  have hc' : 0 ≤ 1+ξ-c := by change 0<ξ at hξ; linarith
  let F := fun n => normalTail b ((1+ξ-c)*extremeScale n)
  have pos : ∀ᶠ n in atTop, 0<F n := Eventually.of_forall fun _ => normalTail_pos hb _
  have lim := constant_factor_limit (F:=F) (G:=fun n => (1/2)*F n) (l:=1/2) (u:=1/2)
    (by norm_num) (by norm_num) pos (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩) (normalTail_exponent hb hc')
  have hw := exponent_window (Eventually.of_forall (fun n => mul_pos (by norm_num : (0:ℝ)<1/2) (normalTail_pos hb ((1+ξ-c)*extremeScale n)))) lim hy' (lt_add_one _)
  filter_upwards [typical_winners hab hξ hξ1 1,(typical_size a).eventually hw] with x hx h
  intro i hi
  apply h.1.trans_le (le_trans _ (hx i).1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact tail_mono b (by linarith : (1+ξ)*extremeScale x.1-x.2 i ≤ (1+ξ-c)*extremeScale x.1)

/-- Upper rate for all experts whose context mean is below c times the extreme scale. -/
theorem cold_winner_upper {a b : NNReal} (hb : 0<b) (hab : a+b=1) {c y : ℝ}
    (hc : c<1) (hy : -(1-c)^2/b < y) :
    ∀ᶠ x in typical a, ∀ i, x.2 i ≤ c*extremeScale x.1 → conditionalWinner b x.2 i < (x.1:ℝ)^y := by
  let f := fun t : ℝ => -(1-t-c)^2/(b:ℝ)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < y :=
    ((show Continuous f by dsimp [f]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f] using hy))
  obtain ⟨ξ,⟨hy',hξ⟩,hξ1⟩ := (near.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < min 1 (1-c) by exact lt_min zero_lt_one (sub_pos.mpr hc)))) |>.exists
  have hc' : 0 ≤ 1-ξ-c := by linarith [(lt_min_iff.mp hξ1).2]
  let F := fun n => normalTail b ((1-ξ-c)*extremeScale n)
  have pos : ∀ᶠ n in atTop, 0<F n := Eventually.of_forall fun _ => normalTail_pos hb _
  have lim := constant_factor_limit (F:=F) (G:=fun n => 2*F n) (l:=2) (u:=2)
    (by norm_num) (by norm_num) pos (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩) (normalTail_exponent hb hc')
  have hhi := exponent_window (pos.mono fun _ h => mul_pos (by norm_num : (0:ℝ)<2) h) lim (sub_lt_self _ zero_lt_one) hy'
  have hlo := exponent_window pos (normalTail_exponent hb hc') (sub_lt_self _ zero_lt_one) (lt_add_one _)
  filter_upwards [typical_winners hab hξ (lt_min_iff.mp hξ1).1 (-(f ξ-1)),(typical_size a).eventually hhi,
    (typical_size a).eventually hlo] with x hx high low
  intro i hi
  apply (hx i).2.trans_lt (lt_of_le_of_lt _ high.2)
  have hm := tail_mono b (by linarith : (1-ξ-c)*extremeScale x.1 ≤ (1-ξ)*extremeScale x.1-x.2 i)
  simp only [neg_neg] 
  change (x.1:ℝ)^(f ξ-1) < F x.1 ∧ _ at low
  change _ ≤ 2*F x.1
  change normalTail b _ ≤ F x.1 at hm
  linarith [low.1]

end MoeStraggler
