module
public import MoeStraggler.CriticalCounts
public import MoeStraggler.FrozenEdge

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private noncomputable def stripeIntegral {n : ℕ} (z : Fin n → ℝ) (v : ℝ) :=
  ∫ x in Ioc 0 v, edgeWeight x*depthCount z x
private noncomputable def idealIntegral (v : ℝ) :=
  2*edgeIntensity*(Real.exp v-1)-edgeIntensity*(1-Real.exp (-2*v))

private theorem layer_one {w v : ℝ} (hw : 0 ≤ w) :
    (∫ x in Ioc 0 v, (Ioi w).indicator edgeWeight x)=
      if w<v then Real.exp (-2*w)-Real.exp (-2*v) else 0 := by
  rw [setIntegral_indicator measurableSet_Ioi,show Ioc 0 v ∩ Ioi w=Ioc w v by ext x; simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioi]; grind]
  split_ifs with h
  · rw [←intervalIntegral.integral_of_le h.le]
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=v)
      (f:=fun x : ℝ => -Real.exp (-2*x)) (f':=edgeWeight)
      (fun x _ => by convert ((((hasDerivAt_id x).const_mul (-2:ℝ)).exp).neg) using 1 <;> simp [edgeWeight] <;> ring <;> rfl)
      (by apply Continuous.intervalIntegrable; unfold edgeWeight; fun_prop)
    rw [H]; ring
  · simp [Set.Ioc_eq_empty_of_le (le_of_not_gt h)]

private theorem stripe_id {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (v : ℝ) :
    stripeIntegral z v = ∑ i, if z i<v then Real.exp (-2*z i)-Real.exp (-2*v) else 0 := by
  classical
  have eqn (x) : edgeWeight x*depthCount z x = ∑ i,(Ioi (z i)).indicator edgeWeight x := by
    unfold depthCount; rw [mul_sum]; apply sum_congr rfl; intro i _
    by_cases h : z i < x <;> simp [Set.indicator_apply,h]
  unfold stripeIntegral; simp_rw [eqn]
  rw [integral_finsetSum]; simp_rw [layer_one (hz _)]
  intro i _
  apply Integrable.indicator _ measurableSet_Ioi
  exact (Continuous.integrableOn_Icc (f:=edgeWeight) (by unfold edgeWeight; fun_prop)).mono_set Ioc_subset_Icc_self

private theorem layer_upper {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (S : Finset (Fin n)) (v : ℝ) :
    mass (fun i => Real.exp (-2*z i)) S ≤ S.card*Real.exp (-2*v)+stripeIntegral z v := by
  classical
  let f := fun i => if z i<v then Real.exp (-2*z i)-Real.exp (-2*v) else 0
  have e (i) : Real.exp (-2*z i) ≤ Real.exp (-2*v)+f i := by
    dsimp [f]; split_ifs with h
    · linarith
    · simp only [add_zero]; apply Real.exp_le_exp.mpr; linarith
  have pos (i) : 0 ≤ f i := by dsimp [f]; split_ifs with h; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)); rfl
  have H := sum_le_sum (s:=S) (fun i _ => e i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at H
  exact H.trans (add_le_add_right ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)).trans_eq (stripe_id z hz v).symm) _)

private theorem layer_exact {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (v : ℝ) :
    let S := univ.filter (fun i => z i<v)
    (S.card:ℝ)=depthCount z v ∧
    mass (fun i => Real.exp (-2*z i)) S=S.card*Real.exp (-2*v)+stripeIntegral z v := by
  classical
  dsimp only
  constructor
  · unfold depthCount; rw [←sum_filter]; simp
  · rw [stripe_id z hz v,←sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold mass; ring

private theorem ideal_id {v : ℝ} (hv : 0 ≤ v) :
    (∫ x in Ioc 0 v,edgeWeight x*modelCount x)=idealIntegral v := by
  have identity (x : ℝ) : edgeWeight x*modelCount x=2*edgeIntensity*Real.exp x-2*edgeIntensity*Real.exp (-2*x) := by
    have h : Real.exp (-2*x)*Real.exp (3*x)=Real.exp x := by rw [←Real.exp_add]; congr 1; ring
    unfold edgeWeight modelCount; linear_combination (2*edgeIntensity)*h
  rw [←intervalIntegral.integral_of_le hv]
  let f := fun x => 2*edgeIntensity*Real.exp x+edgeIntensity*Real.exp (-2*x)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=v) (f:=f)
    (f':=fun x => edgeWeight x*modelCount x) (fun x _ => by
      rw [identity]; convert (((Real.hasDerivAt_exp x).const_mul (2*edgeIntensity)).add
        ((((hasDerivAt_id x).const_mul (-2:ℝ)).exp).const_mul edgeIntensity)) using 1 <;> simp [f] <;> ring <;> rfl)
    (by apply Continuous.intervalIntegrable; unfold edgeWeight modelCount; fun_prop)
  rw [H]; simp [f,idealIntegral]; ring

private theorem stripe_accuracy {n : ℕ} (z : Fin n → ℝ) {v V : ℝ} (hv : 0 ≤ v) (leV : v ≤ V) :
    |stripeIntegral z v-idealIntegral v| ≤ edgeError z V := by
  let f := fun x => edgeWeight x*depthCount z x
  let g := fun x => edgeWeight x*modelCount x
  have fi (v : ℝ) : IntegrableOn f (Ioc 0 v) := by
    apply (integrableOn_const (C:=2*(n:ℝ)) (by simp : volume (Ioc 0 v) ≠ ⊤)).mono'
    · apply Measurable.aestronglyMeasurable; apply Measurable.mul (by unfold edgeWeight; fun_prop)
      apply Finset.measurable_fun_sum; intro i _; apply Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 v) measurableSet_Ioc] with x hx
      have pos : 0 ≤ depthCount z x := by apply sum_nonneg; intro i _; split <;> norm_num
      have upper : depthCount z x ≤ n := by
        apply (sum_le_sum (f:=fun i => if z i < x then (1:ℝ) else 0) (g:=fun _ => 1) (fun _ _ => by split <;> norm_num)).trans_eq; simp
      dsimp only [f]; rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by dsimp [edgeWeight]; positivity) pos)]
      exact mul_le_mul (by dsimp [edgeWeight]; nlinarith [Real.exp_le_one_iff.mpr (show -2*x ≤ 0 by linarith [hx.1])]) upper pos (by norm_num)
  have gi (v : ℝ) : IntegrableOn g (Ioc 0 v) := (Continuous.integrableOn_Icc (f:=g) (by unfold g edgeWeight modelCount; fun_prop)).mono_set Ioc_subset_Icc_self
  have eqn (x) : |f x-g x|=edgeWeight x*|depthCount z x-modelCount x| := by
    rw [←abs_of_nonneg (show 0 ≤ edgeWeight x by dsimp [edgeWeight]; positivity),←abs_mul]
    dsimp [f,g]; congr 1; ring
  rw [←ideal_id hv]
  change |(∫ x in Ioc 0 v,f x)-(∫ x in Ioc 0 v,g x)| ≤ _
  rw [←integral_sub (fi v) (gi v)]
  apply abs_integral_le_integral_abs.trans
  have mono := setIntegral_mono_set ((fi V).sub (gi V)).abs
    (Eventually.of_forall fun x => abs_nonneg ((f-g) x)) (Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioc_right leV hx : Ioc 0 v ≤ᵐ[volume] Ioc 0 V)
  simp only [Pi.sub_apply] at mono
  simpa only [eqn,edgeError] using mono

private theorem cube_root (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3=x := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx]; norm_num

noncomputable def criticalWindow (K : ℕ) := Real.log (1000000*((K:ℝ)+1))
private theorem window_large (K : ℕ) :
    0 ≤ criticalWindow K ∧ Real.exp (criticalWindow K)=1000000*((K:ℝ)+1) := by
  have k := Nat.cast_nonneg (α:=ℝ) K
  exact ⟨Real.log_nonneg (by linarith),Real.exp_log (by linarith)⟩

private theorem small_score {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i)
    (K : ℕ) (err : edgeError z (criticalWindow K) ≤ edgeIntensity/2)
    (S : Finset (Fin n)) (hS : S.card ≤ K) :
    mass (fun i => Real.exp (-2*z i)) S/(S.card:ℝ)^(1/3:ℝ) ≤ 30000-1/((K:ℝ)+1) := by
  let k : ℝ := S.card
  let q := k^(1/3:ℝ)
  let V := criticalWindow K
  have kp : 0 ≤ k := Nat.cast_nonneg _
  have Kp := Nat.cast_nonneg (α:=ℝ) K
  have KK : 0 < (K:ℝ)+1 := by linarith
  have delta : 1/((K:ℝ)+1) ≤ 1 := (div_le_one KK).mpr (by linarith)
  have qp : 0 ≤ q := Real.rpow_nonneg kp _
  have id : q^3=k := cube_root k kp
  change mass _ S/q ≤ _
  by_cases empty : S.card=0
  · simp only [card_eq_zero.mp empty,mass,sum_empty,zero_div]; linarith
  have k1 : 1 ≤ k := by dsimp [k]; exact_mod_cast (show 1 ≤ S.card by omega)
  have q1 : 1 ≤ q := Real.one_le_rpow k1 (by norm_num)
  have qp' : 0 < q := zero_lt_one.trans_le q1
  have lk : q ≤ k := by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (show 0 ≤ q^2+q by positivity)]
  have limit : q ≤ (K:ℝ) := lk.trans (Nat.cast_le.mpr hS)
  apply (div_le_iff₀ qp').mpr
  by_cases sm : q ≤ 100
  · have upper := sum_le_sum (s:=S) (g:=fun _ => (1:ℝ)) (fun i _ => Real.exp_le_one_iff.mpr (show -2*z i ≤ 0 by linarith [hz i]))
    simp only [sum_const,nsmul_eq_mul,mul_one] at upper
    change mass (fun i => Real.exp (-2*z i)) S ≤ k at upper
    have b := mul_le_mul_of_nonneg_right (show q^2 ≤ 10000 by nlinarith [mul_nonneg (sub_nonneg.mpr sm) (show 0 ≤ 100+q by linarith)]) qp
    nlinarith [mul_le_mul_of_nonneg_right delta qp]
  · let v := Real.log (q/100)
    have v0 : 0 ≤ v := Real.log_nonneg (by linarith)
    have ev : Real.exp v=q/100 := Real.exp_log (by positivity)
    have vV : v ≤ V := Real.exp_le_exp.mp (by rw [ev,(window_large K).2]; linarith)
    have hi := (abs_le.mp ((stripe_accuracy z v0 vV).trans err)).2
    have up := layer_upper z hz S v
    have en : Real.exp (-2*v)*(q/100)^2=1 := by
      rw [←ev,←Real.exp_nat_mul,←Real.exp_add]; norm_num
    have term : k*Real.exp (-2*v)=10000*q := by
      rw [←id]; linear_combination (10000*q)*en
    have e1 := Real.exp_le_one_iff.mpr (show -2*v ≤ 0 by linarith)
    change mass _ S ≤ k*Real.exp (-2*v)+stripeIntegral z v at up
    rw [term] at up
    unfold idealIntegral at hi; rw [ev] at hi
    have sub : 1/((K:ℝ)+1)*q ≤ 1 := by rw [one_div_mul_eq_div,div_le_one KK]; linarith
    linarith

private theorem trial_score {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i)
    (K : ℕ) (err : edgeError z (criticalWindow K) ≤ edgeIntensity/2)
    (count : |depthCount z (criticalWindow K)-modelCount (criticalWindow K)| ≤
      edgeIntensity*Real.exp (3*criticalWindow K/2)) :
    ∃ T : Finset (Fin n), 30000-1/((K:ℝ)+1) <
      mass (fun i => Real.exp (-2*z i)) T/(T.card:ℝ)^(1/3:ℝ) := by
  classical
  let V := criticalWindow K
  let b := Real.exp V
  let T := univ.filter (fun i => z i<V)
  let N : ℝ := T.card
  let q := N^(1/3:ℝ)
  have Kp := Nat.cast_nonneg (α:=ℝ) K
  have KK : 0 < (K:ℝ)+1 := by linarith
  have bb : b=1000000*((K:ℝ)+1) := (window_large K).2
  have v0 : 0 ≤ V := (window_large K).1
  have bp : 1 ≤ b := Real.one_le_exp v0
  obtain ⟨card,total⟩ := layer_exact z hz V
  change N=depthCount z V at card
  change mass _ T=N*Real.exp (-2*V)+stripeIntegral z V at total
  have en : 0 < Real.exp (-2*V) := Real.exp_pos _
  have loss := (abs_le.mp ((stripe_accuracy z v0 le_rfl).trans err)).1
  unfold idealIntegral at loss
  change |depthCount z V-modelCount V| ≤ _ at count
  rw [←card] at count
  have neg := mul_le_mul_of_nonneg_right (abs_le.mp count).1 en.le
  have up := (abs_le.mp count).2
  dsimp [modelCount] at neg up
  have eq1 : Real.exp (3*V)*Real.exp (-2*V)=b := by rw [←Real.exp_add]; dsimp [b]; congr 1; ring
  have eq2 : Real.exp (3*V/2)*Real.exp (-2*V) ≤ 1 := by rw [←Real.exp_add]; apply Real.exp_le_one_iff.mpr; linarith
  have lower : 3*edgeIntensity*b-5*edgeIntensity ≤ mass (fun i => Real.exp (-2*z i)) T := by
    change _ ≤ mass _ T; rw [total]; change _ ≤ N*_+stripeIntegral z V
    change -(edgeIntensity/2) ≤ stripeIntegral z V-(2*edgeIntensity*(b-1)-edgeIntensity*(1-Real.exp (-2*V))) at loss
    nlinarith [neg]
  have exp3 : Real.exp (3*V)=b^3 := by dsimp [b]; rw [←Real.exp_nat_mul]; norm_num
  have exp2 : Real.exp (3*V/2) ≤ b^2 := by dsimp [b]; rw [←Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith
  rw [exp3] at up
  have upper : N ≤ (100*(b+1))^3 := by nlinarith [sq_nonneg b]
  have np : 0 < N := by
    by_contra! no
    have nn : (T.card:ℝ)=0 := le_antisymm no (Nat.cast_nonneg T.card)
    have empty : T=∅ := card_eq_zero.mp (by exact_mod_cast nn)
    simp [empty,mass] at lower; linarith
  have qp : 0 < q := Real.rpow_pos_of_pos np _
  have qbig : q ≤ 100*(b+1) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by linarith)
    exact (cube_root N np.le).le.trans upper
  refine ⟨T,(lt_div_iff₀ qp).mpr ?_⟩
  have δ : 1/((K:ℝ)+1) ≤ 1 := (div_le_one KK).mpr (by linarith)
  have j := mul_le_mul_of_nonneg_left qbig (show 0 ≤ 30000-1/((K:ℝ)+1) by linarith)
  apply j.trans_lt; apply lt_of_lt_of_le _ lower
  have scale : 80000 < (b+1)/((K:ℝ)+1) := (lt_div_iff₀ KK).mpr (by rw [bb]; linarith)
  rw [div_eq_mul_inv] at scale; simp only [one_div]
  linarith

/-- On the uniform count event, every bounded-cardinality competitor is strictly
    beaten by the same threshold set at a finite, explicitly chosen depth. -/
theorem critical_cut_comparison {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i)
    (K : ℕ) (err : edgeError z (criticalWindow K) ≤ edgeIntensity/2)
    (count : |depthCount z (criticalWindow K)-modelCount (criticalWindow K)| ≤
      edgeIntensity*Real.exp (3*criticalWindow K/2)) :
    ∃ T : Finset (Fin n), ∀ S : Finset (Fin n), S.card ≤ K →
      mass (fun i => Real.exp (-2*z i)) S/(S.card:ℝ)^(1/3:ℝ) <
      mass (fun i => Real.exp (-2*z i)) T/(T.card:ℝ)^(1/3:ℝ) := by
  obtain ⟨T,hT⟩ := trial_score z hz K err count
  exact ⟨T,fun S h => (small_score z hz K err S h).trans_lt hT⟩
end MoeStraggler
