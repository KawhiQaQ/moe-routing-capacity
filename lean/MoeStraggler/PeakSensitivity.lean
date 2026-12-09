module
public import MoeStraggler.GaussianShift

@[expose] public section
namespace MoeStraggler
open Filter Topology Set Finset ProbabilityTheory MeasureTheory

private theorem singleton_meas {n : ℕ} (i : Fin n) : MeasurableSet (winnerSet ({i}:Finset (Fin n))) := by
  rw [show winnerSet ({i}:Finset (Fin n))=⋂ j,{z : Fin n → ℝ | z j≤z i} by ext; simp [winnerSet]]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

/-- Raising one mean cannot increase any competing winning probability. -/
theorem lift_other_winner {n : ℕ} (i j : Fin n) (ne : j≠i) (b : NNReal) (m : Fin n → ℝ) {h : ℝ} (hh : 0≤h) :
    conditionalWinner b (liftCoord i h m) j ≤ conditionalWinner b m j := by
  unfold conditionalWinner; rw [←gaussian_lift_law,measureReal_def,Measure.map_apply (gaussian_lift_measurable ..) (singleton_meas _)]
  apply measureReal_mono (μ:=Measure.pi (fun j => gaussianReal (m j) b))
  rintro w ⟨k,hk,H⟩; have kj := mem_singleton.mp hk; subst k
  refine ⟨j,mem_singleton_self _,fun k => ?_⟩
  have M := H k
  by_cases hk : k=i <;> simp [liftCoord,hk,ne] at M ⊢ <;> linarith

/-- Conditional probability before increasing one Gaussian mean, bounded by its
    probability afterwards. The discarded low-score event has its exact box mass. -/
theorem lift_winner_gain {n : ℕ} (i : Fin n) {b : NNReal} (hb : 0<b) (m : Fin n → ℝ)
    {h t k : ℝ} (hh : 0≤h) (factor : k*(b:ℝ) ≤ h*(t-m i)-h^2/2) :
    conditionalWinner b m i ≤ Real.exp (-k)*conditionalWinner b (liftCoord i h m) i + conditionalMaxCDF b t m := by
  let S := winnerSet ({i}:Finset (Fin n))
  let B := S ∩ {w : Fin n → ℝ | t≤w i}
  let box := Set.univ.pi (fun _ : Fin n => Set.Iic t)
  have mB : MeasurableSet B := (singleton_meas _).inter (measurableSet_le measurable_const (measurable_pi_apply _))
  let P := Measure.pi (fun j => gaussianReal (m j) b)
  let Q := Measure.pi (fun j => gaussianReal (liftCoord i h m j) b)
  have cov : S⊆B ∪ box := by
    intro w hw; by_cases hi : t≤w i
    · exact Or.inl ⟨hw,hi⟩
    · apply Or.inr; rintro j _
      have H : ∀ j,w j≤w i := by simpa [S,winnerSet] using hw
      exact (H j).trans (le_of_not_ge hi)
  have inv : liftCoord i (-h) (liftCoord i h m)=m := by funext j; by_cases ne : j=i <;> simp [liftCoord,ne]
  have H := lift_event_bound i hb (liftCoord i h m) (-h) (-k) B mB (Ici t) (fun _ h => h.2) (by
    intro x hx; apply (div_le_iff₀ (show 0<(b:ℝ) from hb)).mpr
    simp only [liftCoord,ite_true,neg_sq]; nlinarith [mul_le_mul_of_nonneg_left (show t≤x from hx) hh])
  rw [inv] at H
  have hm : P.real box=conditionalMaxCDF b t m := by
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]; apply prod_congr rfl; intro j _
    exact shift_cdf _ _ _
  calc P.real S ≤ P.real B+P.real box := (measureReal_mono cov).trans (measureReal_union_le _ _)
       _ ≤ _ := by rw [hm]; apply add_le_add_left; exact H.trans (mul_le_mul_of_nonneg_left
                     (measureReal_mono (μ:=Q) (show B⊆S from inter_subset_left)) (Real.exp_pos _).le)

private theorem small_box {a b : NNReal} (hab : a+b=1) {c : ℝ} (hc : 0≤c) (hc1 : c<1) :
    ∀ᶠ x in typical a, conditionalMaxCDF b (c*extremeScale x.1) x.2 < (x.1:ℝ)^(-(2:ℝ)) := by
  apply (typical_iff _ _).mpr
  have L := max_cdf_superpolynomial (v:=1) (by norm_num) hc (by norm_num only [NNReal.coe_one]; nlinarith [mul_pos (sub_pos.mpr hc1) (show 0<1+c by linarith)]) 2
  have U := max_cdf_supercritical (v:=1) (c:=2) (by norm_num) (by norm_num) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (by simpa only [zero_add,Pi.add_apply,Pi.sub_apply] using L.add U)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have H := gaussian_environment_bad (ι:=Fin n) a b (c*extremeScale n) (2*extremeScale n) ((n:ℝ)^(-(2:ℝ))) 1
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) zero_lt_one
  simp only [hab,Fintype.card_fin,div_one] at H
  apply le_trans _ H
  apply measureReal_mono (μ:=envLaw a n); intro u h; exact Or.inl (le_of_not_gt h)

/-- For a typical environment, at most O(1/sqrt(log n)) increase in the
    winning expert's shared mean at least doubles the peak route probability. -/
theorem typical_peak_sensitive {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x in typical a, ∃ i, x.2 i≤extremeScale x.1 ∧
      conditionalWinner b x.2 i=peakMass (conditionalWinner b x.2) ∧
      2*peakMass (conditionalWinner b x.2) ≤ conditionalWinner b (liftCoord i (K/extremeScale x.1) x.2) i := by
  let r := Real.sqrt a
  let s := (1+r)/2
  let c := (1+s)/2
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have rsq : r^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have rn : 0≤r := Real.sqrt_nonneg _
  have rp : r<1 := by nlinarith [sq_nonneg (r-1),show 0<(b:ℝ) from hb]
  have rs : r<s := by dsimp [s]; linarith
  have s1 : s<1 := by dsimp [s]; linarith
  have sc : s<c := by dsimp [c]; linarith
  have c1 : c<1 := by dsimp [c]; linarith
  let K := 4/(c-s)
  have kp : 0<K := div_pos (by norm_num) (sub_pos.mpr sc)
  refine ⟨K,kp,?_⟩
  have size := typical_size a
  filter_upwards [env_below ha (rn.trans rs.le) (show (a:ℝ)<s^2 by rw [←rsq]; exact sq_lt_sq' (by linarith) rs),
    small_box hab (rn.trans (rs.trans sc).le) c1,size.eventually_gt_atTop 4,
    size.eventually (extremeScale_atTop.eventually_gt_atTop K)] with x bound bx hn big
  let N : ℝ := x.1
  let L := extremeScale x.1
  let p := conditionalWinner b x.2
  have hn0 : 0<x.1 := by omega
  have np : 0<N := Nat.cast_pos.mpr hn0
  have four : 4<N := by dsimp [N]; exact_mod_cast hn
  have lp : 0<L := kp.trans big
  obtain ⟨i,_,eqn⟩ := exists_mem_eq_sup' (s:=univ) (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0)) p
  have pe : peakMass p=p i := by simpa [peakMass,hn0] using eqn
  have total := gaussian_winner_total hn0 hb x.2
  have cap := sum_le_sum (s:=univ) fun j _ => ((peakMass_bounds hn0 p).1 j).trans_eq pe
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cap
  change ∑ j,p j=1 at total; rw [total] at cap
  have tiny : N^(-(2:ℝ)) ≤ p i/4 := by
    rw [Real.rpow_neg np.le,Real.rpow_two,inv_eq_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos np) (by norm_num : (0:ℝ)<4)).mpr
    nlinarith [mul_le_mul_of_nonneg_left cap np.le]
  have factor : 2*(b:ℝ) ≤ (K/L)*(c*L-x.2 i)-(K/L)^2/2 := by
    have small := (div_lt_one lp).mpr big
    have lo := mul_le_mul_of_nonneg_left (sub_le_sub_left (bound i) (c*L)) (div_nonneg kp.le lp.le)
    have e : K/L*(c*L-s*L)=4 := by dsimp [K]; field_simp [sub_ne_zero.mpr sc.ne'] <;> ring
    rw [e] at lo
    nlinarith [sq_le_sq' (by linarith [div_pos kp lp] : -(1:ℝ)≤K/L) small.le]
  have H := lift_winner_gain i hb x.2 (div_nonneg kp.le lp.le) factor
  have m := (bx.le.trans tiny)
  have e : Real.exp (-(2:ℝ))≤1/3 := by
    rw [Real.exp_neg,inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 2])
  have HH := mul_le_mul_of_nonneg_right e (show 0≤conditionalWinner b (liftCoord i (K/L) x.2) i from measureReal_nonneg)
  exact ⟨i,(bound i).trans (by linarith [mul_le_mul_of_nonneg_right s1.le lp.le]),pe.symm, by
    change 2*peakMass p≤conditionalWinner b (liftCoord i (K/L) x.2) i; rw [pe]; change p i≤_+_ at H
    change conditionalMaxCDF b (c*L) x.2≤p i/4 at m; linarith [show 0≤p i from measureReal_nonneg]⟩
end MoeStraggler
