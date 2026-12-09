module
public import MoeStraggler.FrozenEdge
public import MoeStraggler.GaussianPeak

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private noncomputable def stripe (L t : ℝ) := (Ioc (t-1) t).indicator (fun z => Real.exp (L*(z-t)))

private theorem stripe_prob (L t : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    let f := stripe L t
    let S := fun z : Fin n → ℝ => ∑ i,f (z i)
    let m := n*(∫ z,f z ∂gaussianReal 0 1)
    0 < m → (envLaw 1 n).real {z | S z ≤ m/2} ≤ 4/m := by
  classical
  let f := stripe L t
  have fn (z : ℝ) : 0 ≤ f z := indicator_nonneg (fun z _ => (Real.exp_pos _).le) _
  have f1 (z : ℝ) : f z ≤ 1 := by
    by_cases h : z∈Ioc (t-1) t
    · rw [show f z=Real.exp (L*(z-t)) from indicator_of_mem h _]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr h.2))
    · rw [show f z=0 from indicator_of_notMem h _]; norm_num
  have mem : MemLp f 2 (gaussianReal 0 1) := MemLp.of_bound
    (by dsimp [f,stripe]; apply Measurable.aestronglyMeasurable; exact Measurable.indicator (by fun_prop) measurableSet_Ioc) 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (fn z)]; exact f1 z)
  let S := fun z : Fin n → ℝ => ∑ i,f (z i)
  let m := (n:ℝ)*(∫ z,f z ∂gaussianReal 0 1)
  have mom : ∫ z,S z ∂envLaw 1 n=m := by
    unfold S envLaw; rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (i:=i) (μ:=fun _ : Fin n => gaussianReal 0 1) (mem.integrable (by norm_num)))]
    simp_rw [integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) mem.aestronglyMeasurable]
    simp [m]
  have var : variance S (envLaw 1 n) ≤ m := by
    have e : S=∑ i : Fin n, (fun z => f (z i)) := by funext z; simp [S]
    rw [e,envLaw,variance_sum_pi (X:=fun _ : Fin n => f) (fun _ => mem)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (variance_le_expectation_sq mem.aestronglyMeasurable).trans
    apply integral_mono (memLp_two_iff_integrable_sq mem.aestronglyMeasurable |>.mp mem) (mem.integrable (by norm_num))
    intro z; exact (sq_le (fn z) (f1 z))
  have ms : MemLp S 2 (envLaw 1 n) := memLp_finsetSum _ (fun i _ => mem.comp_measurePreserving (measurePreserving_eval _ i))
  change 0 < m → (envLaw 1 n).real {z | S z ≤ m/2} ≤ 4/m
  intro hm
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq ms (half_pos hm))
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),mom] at bound
  apply (measureReal_mono (μ:=envLaw 1 n) (s₂:={z | m/2≤|S z-m|}) (fun z h => by
    change S z ≤ m/2 at h; exact le_trans (by linarith : m/2≤ -(S z-m)) (neg_le_abs _))).trans
  apply bound.trans
  exact (div_le_div_of_nonneg_right var (sq_nonneg _)).trans_eq (by field_simp; ring)

private theorem stripe_mean {L t k : ℝ} (h : 0 ≤ L-t) (hk : L-t ≤ k) :
    stdPDF t*Real.exp (-k-1) ≤ ∫ z,stripe L t z ∂gaussianReal 0 1 := by
  let I := Ioc (t-1) t
  let c := stdPDF t*Real.exp (-k-1)
  have dom (z : ℝ) (hz : z∈I) : c ≤ stdPDF z*Real.exp (L*(z-t)) := by
    have H : -1 ≤ z-t := by linarith [hz.1]
    have J : z-t ≤ 0 := sub_nonpos.mpr hz.2
    have S : (z-t)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr H) (by linarith : 0 ≤ 1-(z-t))]
    have sh : stdPDF z=stdPDF t*Real.exp (-t*(z-t)-(z-t)^2/2) := by convert edge_pdf_shift t (z-t) using 2 <;> ring
    rw [sh,mul_assoc,←Real.exp_add]; apply mul_le_mul_of_nonneg_left _ (show 0 ≤ stdPDF t from gaussianPDFReal_nonneg ..)
    apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg h (show 0 ≤ z-t+1 by linarith)]
  have finite : volume I≠⊤ := by dsimp [I]; simp
  have Iint : IntegrableOn (fun z => stdPDF z*Real.exp (L*(z-t))) I := by
    apply ContinuousOn.integrableOn_Icc (f:=fun z => stdPDF z*Real.exp (L*(z-t))) (a:=t-1) (b:=t) (by
      unfold stdPDF gaussianPDFReal; fun_prop) |>.mono_set Ioc_subset_Icc_self
  have H := setIntegral_mono_on (integrableOn_const (s:=I) finite) Iint measurableSet_Ioc dom
  rw [setIntegral_const,show volume.real I=1 by dsimp [I]; rw [Real.volume_real_Ioc_of_le (by linarith)]; ring,one_smul] at H
  apply H.trans_eq
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae; filter_upwards with z
  by_cases hh : z∈Set.Ioc (t-1) t <;> simp [stripe,I,hh,stdPDF,smul_eq_mul]

theorem edge_distance {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, extremeScale n-edgeCenter A n ≤ 2*A := by
  filter_upwards [edge_center_scale ha,extremeScale_atTop.eventually_gt_atTop (max (4*A) 1)] with n ht big
  let L := extremeScale n
  let t := edgeCenter A n
  have pos : 0 < L := lt_trans zero_lt_one ((le_max_right _ _).trans_lt big)
  have hh : 4*A < L := (le_max_left _ _).trans_lt big
  have hi := Real.log_le_sub_one_of_pos (mul_pos ha pos)
  have sq : 0 ≤ L^2-2*Real.log (A*L) := by nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) pos.le]
  have eqn : t^2=L^2-2*Real.log (A*L) := Real.sq_sqrt sq
  have T : 0 ≤ t := Real.sqrt_nonneg _
  have tl : t ≤ L := ht.2.2.1
  change L-t ≤ 2*A
  apply (mul_le_mul_iff_left₀ pos).mp
  nlinarith [mul_nonneg T (sub_nonneg.mpr tl)]

/-- The largest normalized REM weight vanishes at and below the glass point. -/
theorem rem_no_condensation {τ : ℝ} (ht : 0 ≤ τ) (ht1 : τ ≤ 1) :
    Tendsto (fun x : Environment => peakMass (remGate τ x)) (typical 1) (𝓝 0) := by
  classical
  apply tendsto_order.mpr; constructor
  · intro r hr; filter_upwards [(typical_size 1).eventually_gt_atTop 0] with x hn
    let j : Fin x.1 := ⟨0,hn⟩
    have non : 0 ≤ remGate τ x j := div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    exact hr.trans_le (non.trans ((peakMass_bounds hn _).1 j))
  · intro δ dpos; apply (typical_iff _ _).mpr; apply tendsto_order.mpr; constructor
    · intro r hr; exact Eventually.of_forall fun _ => hr.trans_le measureReal_nonneg
    · intro ε he
      let c := Real.sqrt (2*Real.pi)
      have cp : 0 < c := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      let A := ε*c/8
      have ap : 0 < A := by dsimp [A]; positivity
      let k := Real.exp (-2*A-1)*A/c
      have kp : 0 < k := div_pos (mul_pos (Real.exp_pos _) ap) cp
      have grow := extremeScale_atTop.const_mul_atTop kp
      filter_upwards [edge_center_scale ap,edge_distance ap,grow.eventually_gt_atTop (max (2/δ) (8/ε)),
        eventually_gt_atTop 0] with n H dist large hn
      let L := extremeScale n
      let t := edgeCenter A n
      have lp : 0 < L := zero_lt_one.trans_le H.1
      have tp : 0 < t := (by linarith [H.2.1] : 0 < edgeCenter A n)
      let S := fun z : Fin n → ℝ => ∑ i,stripe L t (z i)
      let m := (n:ℝ)*(∫ z, stripe L t z ∂gaussianReal 0 1)
      have lb : k*L ≤ m := by
        have J := mul_le_mul_of_nonneg_left (stripe_mean (sub_nonneg.mpr H.2.2.1) dist) (Nat.cast_nonneg n)
        apply le_trans _ J
        have eqn : (n:ℝ)*stdPDF t/L=A/c := H.2.2.2
        rw [div_eq_iff lp.ne'] at eqn
        change k*L ≤ (n:ℝ)*(stdPDF t*Real.exp (-(2*A)-1))
        rw [show k*L=Real.exp (-(2*A)-1)*(A/c*L) by dsimp [k]; rw [neg_mul]; ring,←eqn]; ring_nf; rfl
      have mlarge : max (2/δ) (8/ε) < m := large.trans_le lb
      have mp : 0 < m := (div_pos (by norm_num) dpos).trans ((le_max_left _ _).trans_lt mlarge)
      let X := {z : Fin n → ℝ | ∃ i,t < z i}
      let Y := {z : Fin n → ℝ | S z ≤ m/2}
      have ex : (envLaw 1 n).real X≤ε/2 := by
        have moments := hit_moments n 1 t
        have Hm := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw 1 n) (f:=hits t)
          (Eventually.of_forall fun _ => sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
          (moments.2.2.integrable (by norm_num)) 1
        rw [moments.1,one_mul] at Hm
        apply (measureReal_mono (μ:=envLaw 1 n) (s₂:={z | 1 ≤ hits t z}) (by
          rintro z ⟨i,hi⟩; change 1≤hits t z; rw [←hot_card]; exact_mod_cast (show 1≤(univ.filter fun j => t<z j).card from card_pos.mpr ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩))).trans
        apply Hm.trans
        have J := mul_le_mul_of_nonneg_left (mills_upper tp) (Nat.cast_nonneg n)
        apply J.trans
        have hh : (n:ℝ)*stdPDF t/L=A/c := H.2.2.2
        have h2 : L ≤ 2*t := by have lo : 3*L/4≤t := H.2.1; linarith
        apply (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
        rw [←mul_div_assoc,←mul_div_assoc]; apply (div_le_iff₀ tp).mpr
        have eqn := (div_eq_iff lp.ne').mp hh
        rw [show A/c=ε/8 by dsimp [A]; field_simp] at eqn
        nlinarith [mul_le_mul_of_nonneg_left h2 he.le]
      have ey := stripe_prob L t lp.le n mp
      have small : 4/m<ε/2 := (div_lt_iff₀ mp).mpr (by
        have Hm := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt mlarge); linarith)
      apply lt_of_le_of_lt (measureReal_mono (μ:=envLaw 1 n) (s₂:=X ∪ Y) (by
        intro z bad; by_contra h; rw [Set.mem_union,not_or] at h
        have maxz : ∀ i,z i ≤ t := by simpa [X] using h.1
        have good : m/2 < S z := lt_of_not_ge h.2
        apply bad; apply (peakMass_bounds hn _).2; intro j
        have threshold : 1/δ < S z := by have hi := (le_max_left _ _).trans_lt mlarge; rw [show 2/δ=2*(1/δ) by ring] at hi; linarith
        have sum : S z*remGate τ ⟨n,z⟩ j ≤ 1 := by
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
          have P : 0 < remPartition τ z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
          unfold remGate; rw [←mul_div_assoc,div_le_one P]
          unfold S remPartition; rw [sum_mul]; apply sum_le_sum; intro i _
          by_cases hi : z i∈Ioc (t-1) t
          · rw [show stripe L t (z i)=Real.exp (L*(z i-t)) from indicator_of_mem hi _,←Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 := mul_le_mul_of_nonneg_left (maxz j) ht
            have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr hi.2)
            change L*(z i-t)+τ*L*z j ≤ τ*L*z i
            nlinarith [mul_le_mul_of_nonneg_left h1 lp.le,mul_nonpos_of_nonneg_of_nonpos lp.le h2]
          · rw [show stripe L t (z i)=0 from indicator_of_notMem hi _,zero_mul]; exact (Real.exp_pos _).le
        by_contra! fail
        have H := mul_le_mul_of_nonneg_left fail ((one_div_pos.mpr dpos).le.trans threshold.le)
        linarith [(div_lt_iff₀ dpos).mp threshold]
      )) ((measureReal_union_le _ _).trans_lt (by linarith [ey,small,ex]))
end MoeStraggler
