module
public import MoeStraggler.GaussianHall
public import MoeStraggler.NormalizedGate

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable def lostMass (b : NNReal) (θ : ℝ) (x : Environment) :=
  ∑ i, max 0 (conditionalWinner b x.2 i - (x.1:ℝ)^(θ-1))

theorem power_gap {u v : ℝ} (h : u<v) :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)^u < (n:ℝ)^v := by
  have hl := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 2
  filter_upwards [hl,eventually_gt_atTop 0] with n hh hn
  have H := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos (by positivity : 0<(n:ℝ)) u)
  change _ < (n:ℝ)^(v-u)*(n:ℝ)^u at H
  rwa [←Real.rpow_add (by positivity),sub_add_cancel] at H

private theorem scaled_point {q p C : ℝ} (hp : 0≤p) (hC : 0 < C) (hq : 0<q) :
    (1≤q → max 0 (p-C) ≤ C^(1-q)*p^q) ∧ (q≤1 → min p C ≤ C^(1-q)*p^q) := by
  have prod : C^(1-q)*C^q = C := by rw [←Real.rpow_add hC,sub_add_cancel,Real.rpow_one]
  by_cases hh : p ≤ C
  · constructor
    · intro _; rw [max_eq_left (sub_nonpos.mpr hh)]; positivity
    · intro hsmall; rw [min_eq_left hh]
      have cmp := Real.rpow_le_rpow hp hh (sub_nonneg.mpr hsmall)
      calc p = p^(1-q)*p^q := by rw [←Real.rpow_add_of_nonneg hp (sub_nonneg.mpr hsmall) hq.le,sub_add_cancel,Real.rpow_one]
           _ ≤ _ := mul_le_mul_of_nonneg_right cmp (by positivity)
  · have pp := hC.trans (lt_of_not_ge hh)
    constructor
    · intro hbig; apply max_le (by positivity)
      have cmp := Real.rpow_le_rpow_of_nonpos hC (le_of_not_ge hh) (sub_nonpos.mpr hbig)
      have H := mul_le_mul_of_nonneg_right cmp (Real.rpow_nonneg pp.le q)
      rw [←Real.rpow_add pp,sub_add_cancel,Real.rpow_one] at H
      linarith
    · intro _; rw [min_eq_right (le_of_not_ge hh)]
      apply prod.symm.le.trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC.le (le_of_not_ge hh) hq.le) (by positivity)

theorem loss_upper {a b : NNReal} (hb : 0<b) (hab : a+b=1) {q θ y : ℝ} (hq : 1≤q)
    (hy : 1-q/(b+q*a)+(θ-1)*(1-q)<y) :
    ∀ᶠ x in typical a, lostMass b θ x < (x.1:ℝ)^y := by
  let z := y-(θ-1)*(1-q)
  have hq' := zero_lt_one.trans_le hq
  filter_upwards [gaussian_moment_upper hb hab hq' (by dsimp [z]; linarith : 1-q/(b+q*a)<z),
    (typical_size a).eventually_gt_atTop 0] with x hm hn
  let N : ℝ := x.1
  have hN : 0<N := by dsimp [N]; positivity
  have hrow (i : Fin x.1) := (scaled_point (p:=conditionalWinner b x.2 i) measureReal_nonneg (Real.rpow_pos_of_pos hN (θ-1)) hq').1 hq
  have H := sum_le_sum (s:=univ) (fun i _ => hrow i)
  rw [←mul_sum,←Real.rpow_mul hN.le] at H
  apply H.trans_lt
  calc _ < N^((θ-1)*(1-q))*N^z := mul_lt_mul_of_pos_left hm (by positivity)
       _ = _ := by rw [←Real.rpow_add hN]; dsimp [z,N]; congr 1; ring

/-- Below the bulk line the fraction of accepted demand tends to zero. -/
theorem gaussian_bulk_collapse {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (hθ : θ<a) :
    Tendsto (lostMass b θ) (typical a) (𝓝 1) := by
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  let f := fun q : ℝ => q*a/((b:ℝ)+q*a)
  have hden : (b:ℝ)+1*a≠0 := by linarith
  have hf : ContinuousAt f 1 := by dsimp [f]; fun_prop (disch:=assumption)
  have hf1 : θ<f 1 := by dsimp [f]; rw [one_mul,add_comm,unit,div_one]; exact hθ
  have near : ∀ᶠ q in 𝓝[<] (1:ℝ), θ<f q := (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hf1)
  obtain ⟨q,⟨hθq,hq1⟩,hq⟩ := (near.and (self_mem_nhdsWithin (s:=Iio (1:ℝ)))).and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))) |>.exists
  change q<1 at hq1
  let z := 1-q/(b+q*a)+(θ-1)*(1-q)
  have den : 0<(b:ℝ)+q*a := add_pos_of_pos_of_nonneg hb (mul_nonneg hq.le a.coe_nonneg)
  have eqn : z = (1-q)*(θ-f q) := by
    dsimp [z,f]; field_simp
    nlinarith [congrArg (fun w : ℝ => q*w) unit]
  have hz : z<0 := eqn.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hq1) (sub_neg.mpr hθq))
  let w := z/2-(θ-1)*(1-q)
  have hmoment := gaussian_moment_upper hb hab hq (by dsimp [z,w] at *; linarith : 1-q/(b+q*a)<w)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(z/2)) atTop (𝓝 0) := by
    apply Tendsto.comp (g:=fun t : ℝ => t^(z/2)) _ tendsto_natCast_atTop_atTop
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(z/2))
  have accepted : Tendsto (fun x => 1-lostMass b θ x) (typical a) (𝓝 0) := by
    apply squeeze_zero' _ _ (hlim.comp (typical_size a))
    · filter_upwards [(typical_size a).eventually_gt_atTop 0] with x hn
      rw [←gaussian_winner_total hn hb x.2]; apply sub_nonneg.mpr; apply sum_le_sum
      intro i _; exact max_le measureReal_nonneg (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
    · filter_upwards [hmoment,(typical_size a).eventually_gt_atTop 0] with x h hn
      let N : ℝ := x.1
      have hN : 0<N := by dsimp [N]; positivity
      rw [←gaussian_winner_total hn hb x.2]; dsimp only [lostMass]; rw [←sum_sub_distrib]
      have H := sum_le_sum (s:=univ) (fun i _ =>
        (scaled_point (p:=conditionalWinner b x.2 i) measureReal_nonneg (Real.rpow_pos_of_pos hN (θ-1)) hq).2 hq1.le)
      rw [←mul_sum,←Real.rpow_mul hN.le] at H
      apply le_trans (b:=∑ i, min (conditionalWinner b x.2 i) (N^(θ-1))) _ (H.trans _)
      · apply sum_le_sum; intro i _
        apply le_min <;> linarith [le_max_left 0 (conditionalWinner b x.2 i-N^(θ-1)),le_max_right 0 (conditionalWinner b x.2 i-N^(θ-1))]
      · calc _ ≤ N^((θ-1)*(1-q))*N^w := mul_le_mul_of_nonneg_left h.le (by positivity)
             _ = _ := by rw [←Real.rpow_add hN]; dsimp [w]; congr 1; ring
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub accepted

private theorem loss_lower_trial {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {c θ y : ℝ} (hc : 0≤c) (hc1 : c<1) (hc2 : c^2<a)
    (hhot : θ-1 < -(1-c)^2/b) (hy : y < 1-c^2/a-(1-c)^2/b) :
    ∀ᶠ x in typical a, (x.1:ℝ)^y < lostMass b θ x := by
  let k := 1-c^2/(a:ℝ)
  let z := -(1-c)^2/(b:ℝ)
  have hkz : y < k+z := by dsimp [k,z]; rw [neg_div]; linarith
  obtain ⟨t,ht,tz⟩ := exists_between (max_lt (show y-k<z by linarith) hhot)
  obtain ⟨s,hs,sk⟩ := exists_between (show y-t<k by linarith [(le_max_left (y-k) (θ-1)).trans_lt ht])
  obtain ⟨t',htt',ht'z⟩ := exists_between tz
  filter_upwards [hot_count_lower ha hc hc2 sk,hot_winner_lower hb hab hc1 ht'z,
    (typical_size a).eventually (power_gap htt'),(typical_size a).eventually_gt_atTop 1] with x hn hw hgap hn1
  let N : ℝ := x.1
  have hN : 1<N := by dsimp [N]; exact_mod_cast hn1
  have hrow (i : Fin x.1) : (Ioi (c*extremeScale x.1)).indicator (fun _ => (1:ℝ)) (x.2 i)*N^t ≤
      max 0 (conditionalWinner b x.2 i-N^(θ-1)) := by
    by_cases hi : c*extremeScale x.1<x.2 i
    · rw [indicator_of_mem (show _ ∈ Set.Ioi _ from hi),one_mul]
      have cmp := Real.rpow_le_rpow_of_exponent_le hN.le ((le_max_right _ _).trans ht.le)
      have h := hw i hi.le
      apply le_trans _ (le_max_right _ _)
      change 2*N^t < N^t' at hgap
      linarith
    · rw [indicator_of_notMem (show _ ∉ Set.Ioi _ from hi),zero_mul]; exact le_max_left _ _
  have rows := sum_le_sum (s:=univ) (fun i _ => hrow i)
  rw [←sum_mul] at rows
  apply (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith : y<s+t)).trans_le
  rw [Real.rpow_add (zero_lt_one.trans hN)]
  exact (mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg (zero_lt_one.trans hN).le _)).trans rows

/-- Parametric rare phase. c is the unique hot-context threshold where the
    individual routing mass and the prescribed capacity have the same exponent. -/
theorem gaussian_rare_loss_parametric {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {c : ℝ} (hac : (a:ℝ)<c) (hcs : c<Real.sqrt a) :
    let θ := 1-(1-c)^2/(b:ℝ)
    Tendsto (fun x : Environment => Real.log (lostMass b θ x)/Real.log x.1)
      (typical a) (𝓝 (-((c-a)^2)/(a*b))) := by
  intro θ
  have ua : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hp : 0<(a:ℝ) := ha
  have hp' : 0<(b:ℝ) := hb
  have hroot := Real.sq_sqrt a.coe_nonneg
  have c0 := hp.trans hac
  have c1 : c<1 := by nlinarith [sq_nonneg (Real.sqrt a-1),Real.sqrt_nonneg (a:ℝ)]
  let f := fun t : ℝ => 1-t^2/(a:ℝ)-(1-t)^2/(b:ℝ)
  let z := -(c-a)^2/((a:ℝ)*b)
  have heq : f c=z := by
    dsimp [f,z]; field_simp; nlinarith [congrArg (fun w : ℝ => w*c^2) ua,congrArg (fun w : ℝ => w*a) ua]
  have low (y : ℝ) (hy : y<z) : ∀ᶠ x in typical a, (x.1:ℝ)^y < lostMass b θ x := by
    have near : ∀ᶠ t in 𝓝[>] c, y<f t :=
      ((show Continuous f by dsimp [f]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (hy.trans_eq heq.symm))
    obtain ⟨t,⟨hy',ht⟩,hu⟩ := (near.and (self_mem_nhdsWithin (s:=Ioi c))).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min c1 hcs))) |>.exists
    have ht1 := (lt_min_iff.mp hu).1
    have hts := (lt_min_iff.mp hu).2
    change c<t at ht
    apply loss_lower_trial ha hb hab (c0.trans ht).le ht1 _ _ hy'
    · rw [←hroot]; exact sq_lt_sq' (by linarith) hts
    · change 1-(1-c)^2/(b:ℝ)-1 < -(1-t)^2/b
      have hh := sq_lt_sq' (by linarith : -(1-c)<1-t) (by linarith : 1-t<1-c)
      have hh' := div_lt_div_of_pos_right hh hp'
      rw [neg_div]; linarith
  let q := (b:ℝ)*c/(a*(1-c))
  have hden : 0<(a:ℝ)*(1-c) := mul_pos hp (sub_pos.mpr c1)
  have hq : 1<q := (one_lt_div hden).mpr (by nlinarith [congrArg (fun w : ℝ => w*c) ua])
  have qeq : q*((a:ℝ)*(1-c)) = b*c := div_mul_cancel₀ _ hden.ne'
  have den2 : 0<(b:ℝ)+q*a := add_pos hp' (mul_pos (zero_lt_one.trans hq) hp)
  have inv : q/(b+q*a)=c/a := (div_eq_div_iff den2.ne' hp.ne').mpr (by nlinarith)
  have optimal : 1-q/(b+q*a)+(θ-1)*(1-q)=z := by
    rw [inv,←heq]; dsimp [θ,f]
    field_simp
    nlinarith [congrArg (fun w : ℝ => w*(1-c)) qeq]
  apply tendsto_order.mpr; constructor
  · intro y hy
    filter_upwards [low y hy,(typical_size a).eventually_gt_atTop 1] with x h hn
    have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
    apply (lt_div_iff₀ (Real.log_pos hn')).mpr
    simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log (by positivity) h
  · intro y hy
    filter_upwards [loss_upper hb hab hq.le (optimal.trans_lt hy),low _ (sub_lt_self z zero_lt_one),
      (typical_size a).eventually_gt_atTop 1] with x h p hn
    have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
    apply (div_lt_iff₀ (Real.log_pos hn')).mpr
    simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log (lt_of_lt_of_le (by positivity) p.le) h


/-- Explicit capacity-factor boundaries and closed rare-overflow exponent. -/
theorem gaussian_rare_loss_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {θ : ℝ} (low : (a:ℝ)<θ) (high : θ < 2*Real.sqrt a/(1+Real.sqrt a)) :
    Tendsto (fun x : Environment => Real.log (lostMass b θ x)/Real.log x.1) (typical a)
      (𝓝 (-((Real.sqrt b - Real.sqrt (1-θ))^2)/(a:ℝ))) := by
  let A := Real.sqrt a
  let s := Real.sqrt b
  let t := Real.sqrt (1-θ)
  let c := 1-s*t
  have hA : A^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have hs : s^2=(b:ℝ) := Real.sq_sqrt b.coe_nonneg
  have hsp : 0 < s := Real.sqrt_pos.mpr hb
  have u : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hv : 0<(b:ℝ) := hb
  have hA1 : A<1 := by nlinarith [sq_nonneg (A-1)]
  change θ < 2*A/(1+A) at high
  have hh := (lt_div_iff₀ (by dsimp [A]; positivity : 0<1+A)).mp high
  have hθ : θ<1 := by by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg (a:ℝ))]
  have ht : t^2=1-θ := Real.sq_sqrt (sub_nonneg.mpr hθ.le)
  have htp : 0≤t := Real.sqrt_nonneg _
  have hst : t < s := by
    by_contra! h
    have hh' := pow_le_pow_left₀ hsp.le h 2
    linarith 
  have hac : (a:ℝ)<c := by dsimp [c]; nlinarith [mul_lt_mul_of_pos_left hst hsp]
  have hcA : c<A := by
    have bound : (1-A)^2 < b*(1-θ) := by
      have e : (b:ℝ)=(1-A)*(1+A) := by nlinarith
      rw [e]; nlinarith [mul_lt_mul_of_pos_left hh (sub_pos.mpr hA1)]
    have p : (1-A)^2 < (s*t)^2 := by rwa [mul_pow,hs,ht]
    have := (sq_lt_sq).mp p
    rw [abs_of_pos (sub_pos.mpr hA1),abs_of_nonneg (mul_nonneg hsp.le htp)] at this
    dsimp [c]; linarith
  have theta : 1-(1-c)^2/(b:ℝ)=θ := by dsimp [c]; rw [sub_sub_cancel,mul_pow,hs,ht]; field_simp; ring
  have rate : -((c-a)^2)/((a:ℝ)*b) = -(s-t)^2/(a:ℝ) := by
    have eqn : c-a=s*(s-t) := by dsimp [c]; nlinarith
    rw [eqn,mul_pow,hs]; field_simp
  simpa only [theta,rate] using gaussian_rare_loss_parametric ha hb hab hac hcA

end MoeStraggler
