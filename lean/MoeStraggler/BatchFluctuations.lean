module
public import MoeStraggler.PeakSensitivity

@[expose] public section
namespace MoeStraggler
open Filter Topology Set Finset ProbabilityTheory MeasureTheory

private theorem singleton_mass_meas {n : ℕ} (b : NNReal) (i : Fin n) :
    Measurable (fun u : Fin n → ℝ => conditionalWinner b u i) :=
  measurable_heterogeneous_winner id (fun j => measurable_pi_apply j) (fun _ => b) i

private theorem marked_shift {n : ℕ} {a : NNReal} (ha : 0<a) (b : NNReal) {h M C high : ℝ}
    (hpos : 0≤h) (bound : h*(M+h)/(a:ℝ)≤C) (G : Set (Fin n → ℝ)) (hn : 0<n)
    (event : ∀ u∈G, ∃ i, u i≤M ∧ high<conditionalWinner b (liftCoord i h u) i ∧
      ∀ j,j≠i → conditionalWinner b (liftCoord i h u) j≤high) :
    (envLaw a n).real G ≤ Real.exp C*(envLaw a n).real {u | high<peakMass (conditionalWinner b u)} := by
  classical
  let p := fun u : Fin n → ℝ => conditionalWinner b u
  let T := fun i : Fin n => {u : Fin n → ℝ | high<p u i ∧ ∀ j,j≠i → p u j≤high}
  let A := fun i : Fin n => T i ∩ {u : Fin n → ℝ | u i≤M+h}
  have mt (i) : MeasurableSet (T i) := by
    have e : T i={u | high<p u i} ∩ ⋂ j : Fin n, {u | j≠i → p u j≤high} := by ext; simp [T]
    rw [e]; apply MeasurableSet.inter (measurableSet_lt measurable_const (singleton_mass_meas b i)); apply MeasurableSet.iInter
    intro j; by_cases hi : j=i
    · simp [hi]
    · simp only [ne_eq,hi,not_false_eq_true,true_implies]; exact measurableSet_le (singleton_mass_meas b j) measurable_const
  have ma (i) : MeasurableSet (A i) := (mt i).inter (measurableSet_le (measurable_pi_apply i) measurable_const)
  have pair : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j ne; apply Set.disjoint_left.mpr; intro u hi hj; exact hj.1.not_ge (hi.2 j ne.symm)
  have cov : G⊆ ⋃ i, liftCoord i h ⁻¹' A i := by
    intro u hu; obtain ⟨i,ui,big,others⟩ := event u hu
    exact Set.mem_iUnion.mpr ⟨i,⟨⟨big,others⟩,by change liftCoord i h u i≤M+h; simpa [liftCoord] using ui⟩⟩
  have one (i) : (envLaw a n).real (liftCoord i h ⁻¹' A i) ≤ Real.exp C*(envLaw a n).real (T i) := by
    have H := lift_event_bound i ha (fun _ => 0) h C (A i) (ma i) (Iic (M+h)) (fun _ hu => hu.2) (by
      intro t ht; apply le_trans _ bound; apply div_le_div_of_nonneg_right _ a.coe_nonneg
      simp only [sub_zero]; linarith [mul_le_mul_of_nonneg_left (show t≤M+h from ht) hpos,sq_nonneg h])
    have law := gaussian_lift_law (fun _ : Fin n => 0) a i h
    have eqn : (envLaw a n).real (liftCoord i h ⁻¹' A i) =
        (Measure.pi (fun j => gaussianReal (liftCoord i h (fun _ => 0) j) a)).real (A i) := by
      unfold envLaw; rw [measureReal_def,←Measure.map_apply (gaussian_lift_measurable ..) (ma i),law,measureReal_def]
    apply eqn.le.trans; apply H.trans
    exact mul_le_mul_of_nonneg_left (measureReal_mono (μ:=envLaw a n) (show A i⊆T i from inter_subset_left)) (Real.exp_pos _).le
  have eqn := measureReal_iUnion_fintype (μ:=envLaw a n) pair mt
  have incl : (⋃ i,T i) ⊆ {u | high<peakMass (conditionalWinner b u)} := by
    intro u hu; obtain ⟨i,h⟩ := Set.mem_iUnion.mp hu; exact h.1.trans_le ((peakMass_bounds hn _).1 i)
  apply (measureReal_mono cov).trans; apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (fun i _ => one i)).trans
  rw [←mul_sum,←eqn]; exact mul_le_mul_of_nonneg_left (measureReal_mono incl) (Real.exp_pos _).le

/-- Across batches at fixed shared correlation, no deterministic multiplicative scale
    makes the conditional peak probability converge to one. This is stronger than
    divergence of the peak-to-mean ratio. -/
theorem gaussian_peak_nonconcentration {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (s : ℕ → ℝ) (sp : ∀ n,0<s n) :
    ¬Tendsto (fun x : Environment => peakMass (conditionalWinner b x.2)/s x.1) (typical a) (𝓝 1) := by
  classical
  intro H
  obtain ⟨K,kp,sens⟩ := typical_peak_sensitive ha hb hab
  let hi := fun n => (5/4:ℝ)*s n
  let peak := fun x : Environment => peakMass (conditionalWinner b x.2)
  let G := fun n => {u : Fin n → ℝ | (3/4:ℝ)*s n<peak ⟨n,u⟩ ∧ peak ⟨n,u⟩≤hi n ∧ ∃ i,u i≤extremeScale n ∧
    conditionalWinner b u i=peak ⟨n,u⟩ ∧ 2*peak ⟨n,u⟩≤conditionalWinner b (liftCoord i (K/extremeScale n) u) i}
  have band : ∀ᶠ x in typical a, (3/4:ℝ)*s x.1<peak x ∧ peak x≤hi x.1 := by
    filter_upwards [H.eventually (Ioo_mem_nhds (by norm_num : (3/4:ℝ)<1) (by norm_num : (1:ℝ)<5/4))] with x h
    exact ⟨(lt_div_iff₀ (sp _)).mp h.1,((div_lt_iff₀ (sp _)).mp h.2).le⟩
  have freq := (typical_iff a (fun x => x.2∈G x.1)).mp ((band.and sens).mono (fun x h => ⟨h.1.1,h.1.2,h.2⟩))
  let bad := fun n => {u : Fin n → ℝ | hi n<peak ⟨n,u⟩}
  have tail : Tendsto (fun n => (envLaw a n).real (bad n)) atTop (𝓝 0) := by
    have small := (typical_iff a (fun x => peak x≤hi x.1)).mp (band.mono fun _ h => h.2)
    simpa only [bad,not_le] using small
  let C := (K+1)/(a:ℝ)
  have negligible : Tendsto (fun n => (envLaw a n).real (G n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (by simpa using tail.const_mul (Real.exp C))
    filter_upwards [eventually_gt_atTop 0,extremeScale_atTop.eventually_gt_atTop K] with n hn big
    let L := extremeScale n
    have lp : 0<L := kp.trans big
    have hpos : 0≤K/L := (div_pos kp lp).le
    have le1 : K/L≤1 := (div_lt_one lp).mpr big |>.le
    refine marked_shift ha b (h:=K/L) (M:=L) hpos ?_ (G n) hn ?_
    · apply div_le_div_of_nonneg_right _ a.coe_nonneg
      rw [mul_add,div_mul_cancel₀ K lp.ne']
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr le1)]
    · intro u hu; obtain ⟨lo,up,i,ui,win,gain⟩ := hu
      refine ⟨i,ui,?_,?_⟩
      · dsimp only [hi]; linarith [sp n]
      · intro j ne
        exact (lift_other_winner i j ne b u hpos).trans (((peakMass_bounds hn _).1 j).trans up)
  have cover (n : ℕ) : 1 ≤ (envLaw a n).real (G n)+(envLaw a n).real {u | u∉G n} := by
    have h := measureReal_union_le (μ:=envLaw a n) (G n) (G n)ᶜ
    rw [union_compl_self,show (envLaw a n).real Set.univ=1 by simp [measureReal_def]] at h; exact h
  have tiny := negligible.add freq
  have L : (1:ℝ)≤0+0 := le_of_tendsto_of_tendsto' tendsto_const_nhds tiny cover
  norm_num at L
end MoeStraggler
