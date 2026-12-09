module
public import MoeStraggler.GateMoments
public import MoeStraggler.HallLimit

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

theorem hot_count_lower {a : NNReal} (ha : 0<a) {c k : ℝ} (hc : 0≤c) (hc2 : c^2<a)
    (hk : k < 1-c^2/a) :
    ∀ᶠ x in typical a, (x.1:ℝ)^k < hits (c*extremeScale x.1) x.2 := by
  have hz : 0 < 1-c^2/a := sub_pos.mpr ((div_lt_one (show 0<(a:ℝ) from ha)).mpr hc2)
  have lim := hits_exponent ha hc hc2
  filter_upwards [lim.eventually (lt_mem_nhds hk),lim.eventually (lt_mem_nhds hz),(typical_size a).eventually_gt_atTop 1]
    with x h h0 hn
  have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
  let H := hits (c*extremeScale x.1) x.2
  have pos : 0 < H := by
    have non : 0≤H := sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rcases non.eq_or_lt with hh|hh
    · change 0 < Real.log H / _ at h0; simp [←hh] at h0
    · exact hh
  apply (Real.log_lt_log_iff (by positivity) pos).mp
  rw [Real.log_rpow (by positivity)]
  exact (lt_div_iff₀ (Real.log_pos hn')).mp h

theorem gaussian_moment_trial_lower {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {c q y : ℝ} (hc : 0≤c) (hc1 : c<1) (hc2 : c^2<a) (hq : 0<q)
    (hy : y < 1-c^2/a-q*(1-c)^2/b) :
    ∀ᶠ x in typical a, (x.1:ℝ)^y < gateMoment b q x := by
  let k := 1-c^2/(a:ℝ)
  let z := -(1-c)^2/(b:ℝ)
  let e := (k+q*z-y)/(2*(1+q))
  have he : 0<e := by
    apply div_pos _ (by positivity)
    dsimp [k,z]; rw [neg_div,mul_neg,←mul_div_assoc]; linarith
  have hless : y < (k-e)+q*(z-e) := by
    have H : e*(2*(1+q)) = k+q*z-y := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_pos he (by linarith : 0<1+q)]
  filter_upwards [hot_count_lower ha hc hc2 (sub_lt_self k he),hot_winner_lower hb hab hc1 (sub_lt_self z he),
    (typical_size a).eventually_gt_atTop 1] with x hcount hhot hn
  let N : ℝ := x.1
  have hN : 1<N := by dsimp [N]; exact_mod_cast hn
  let v := N^(q*(z-e))
  have rows : hits (c*extremeScale x.1) x.2*v ≤ gateMoment b q x := by
    unfold hits gateMoment; rw [sum_mul]; apply sum_le_sum
    intro i _
    by_cases h : c*extremeScale x.1 < x.2 i
    · rw [Set.indicator_of_mem (show x.2 i ∈ Set.Ioi _ from h),one_mul]
      dsimp [v]; rw [mul_comm q,Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (hhot i h.le).le hq.le
    · rw [Set.indicator_of_notMem (show x.2 i ∉ Set.Ioi _ from h),zero_mul]
      exact Real.rpow_nonneg measureReal_nonneg _
  apply (Real.rpow_lt_rpow_of_exponent_lt hN hless).trans_le
  rw [Real.rpow_add (zero_lt_one.trans hN)]
  exact (mul_le_mul_of_nonneg_right hcount.le (Real.rpow_nonneg (zero_lt_one.trans hN).le _)).trans rows

theorem gaussian_moment_rate {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {q : ℝ} (hq : 0<q) (hqr : (q*a/(b+q*a))^2 < (a:ℝ)) :
    Tendsto (fun x : Environment => Real.log (gateMoment b q x)/Real.log x.1) (typical a)
      (𝓝 (1-q/(b+q*a))) := by
  let c := q*a/((b:ℝ)+q*a)
  have den : 0<(b:ℝ)+q*a := add_pos_of_pos_of_nonneg hb (mul_nonneg hq.le a.coe_nonneg)
  have c0 : 0≤c := div_nonneg (mul_nonneg hq.le a.coe_nonneg) den.le
  have c1 : c<1 := (div_lt_one den).mpr (by linarith [show 0<(b:ℝ) from hb])
  have saddle : 1-c^2/(a:ℝ)-q*(1-c)^2/b = 1-q/(b+q*a) := by
    dsimp [c]; field_simp [show (a:ℝ)≠0 from (show 0<(a:ℝ) from ha).ne', show (b:ℝ)≠0 from (show 0<(b:ℝ) from hb).ne']; ring
  have lower (y : ℝ) (hy : y < 1-q/(b+q*a)) :=
    gaussian_moment_trial_lower ha hb hab c0 c1 hqr hq (hy.trans_eq saddle.symm)
  apply tendsto_order.mpr; constructor
  · intro y hy
    filter_upwards [lower y hy,(typical_size a).eventually_gt_atTop 1] with x hx hn
    have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
    apply (lt_div_iff₀ (Real.log_pos hn')).mpr
    simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log (by positivity) hx
  · intro y hy
    filter_upwards [lower _ (sub_lt_self _ zero_lt_one),gaussian_moment_upper hb hab hq hy,(typical_size a).eventually_gt_atTop 1] with x lo hi hn
    have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
    apply (div_lt_iff₀ (Real.log_pos hn')).mpr
    simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log (lt_of_lt_of_le (by positivity) lo.le) hi

/-- Correlated proactive d-choice, from Gaussian scores all the way to the exact Hall CF. -/
theorem gaussian_multichoice_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {d : ℝ} (hd : 2≤d) :
    Tendsto (fun x : Environment => Real.log (hallCF d (conditionalWinner b x.2))/Real.log x.1)
      (typical a) (𝓝 (d*a/(d-1+a))) := by
  let q := d/(d-1)
  have hd' : 1<d := by linarith
  have conj : d.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hd').mpr rfl
  have hq2 : q≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  let A := Real.sqrt a
  have hA : 0<A := Real.sqrt_pos.mpr ha
  have hA2 : A^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hA1 : A<1 := by nlinarith [show 0<(b:ℝ) from hb,sq_nonneg (A-1)]
  have den : 0<(b:ℝ)+q*a := add_pos_of_pos_of_nonneg hb (mul_nonneg conj.symm.pos.le a.coe_nonneg)
  have hqa : q*A<1+A := by nlinarith [mul_le_mul_of_nonneg_right hq2 hA.le]
  have cA : q*a/(b+q*a)<A := by
    apply (div_lt_iff₀ den).mpr
    have h := mul_pos (sub_pos.mpr hqa) (sub_pos.mpr hA1)
    have h' := mul_pos hA h
    rw [←hA2] at unit ⊢
    calc _ < A*(1-A^2+q*A^2) := by nlinarith
         _ = _ := by rw [show (b:ℝ)=1-A^2 by linarith]
  have hqr : (q*a/(b+q*a))^2 < (a:ℝ) := by
    rw [←hA2]; apply sq_lt_sq' _ (by simpa only [hA2] using cA)
    have := div_nonneg (mul_nonneg conj.symm.pos.le a.coe_nonneg) den.le
    rw [hA2]; linarith
  have hlim := gaussian_moment_rate ha hb hab conj.symm.pos hqr
  have low : ∀ᶠ x in typical a, 0 < gateMoment b q x := by
    filter_upwards [hot_winner_lower hb hab (c:=0) (by norm_num) (sub_lt_self _ zero_lt_one),
      env_above ha (c:=0) (by norm_num) (by simpa using ha),(typical_size a).eventually_gt_atTop 0] with x hh hex hn
    obtain ⟨i,hi⟩ := hex
    have hpos := hh i hi.le
    have pp := Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hpos.le) q
    exact pp.trans_le (single_le_sum (f:=fun j => (conditionalWinner b x.2 j)^q) (fun _ _ => Real.rpow_nonneg measureReal_nonneg _) (mem_univ i))
  have h := hall_rate_of_moment conj (fun x => conditionalWinner b x.2) (fun _ _ => measureReal_nonneg) low hlim
  convert h using 2
  rw [conj.div_conj_eq_sub_one]
  have eqn : q/(b+q*a) = d/(d-1+a) := by
    apply (div_eq_div_iff den.ne' (by linarith [a.coe_nonneg])).mpr
    dsimp [q]; field_simp; nlinarith [congrArg (fun w : ℝ => d*w) unit,congrArg (fun w : ℝ => d^2*w) unit]
  rw [eqn]; field_simp; ring

end MoeStraggler
