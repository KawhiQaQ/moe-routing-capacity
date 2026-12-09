module
public import MoeStraggler.ExtremeWindow
public import MoeStraggler.REMOptimizer

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private theorem empty_prob (n : ℕ) (t : ℝ) :
    (envLaw 1 n).real {u | ∀ i, u i≤t} ≤ Real.exp (-(n*normalTail 1 t)) := by
  have eqn : {u : Fin n → ℝ | ∀ i, u i≤t}=Set.univ.pi (fun _ => Iic t) := by ext; simp only [Set.mem_ofPred_eq,Set.mem_univ_pi,Set.mem_Iic]
  rw [eqn,measureReal_def,envLaw,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change ((gaussianReal 0 1).real (Iic t))^n≤_
  have h : (gaussianReal 0 1).real (Iic t)=1-normalTail 1 t := by rw [normalTail_compl]; ring
  have H := pow_le_pow_left₀ measureReal_nonneg (h.le.trans (Real.one_sub_le_exp_neg _)) n
  simpa only [←Real.exp_nat_mul,mul_neg] using H

private theorem hot_mean {t L u : ℝ} (hL : 0<L) (hu : 0≤u) (ht : t≤L) (hv : L/2≤t-u/L) :
    normalTail 1 (t-u/L) ≤ 2*(stdPDF t/L)*Real.exp u := by
  let v := t-u/L
  have pos : 0<v := lt_of_lt_of_le (half_pos hL) hv
  have pdf : stdPDF v ≤ stdPDF t*Real.exp u := by
    rw [show v=t+(-u/L) by dsimp [v]; ring,edge_pdf_shift]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ stdPDF t from gaussianPDFReal_nonneg ..)
    apply Real.exp_le_exp.mpr
    have m := mul_le_mul_of_nonneg_right ht (div_nonneg hu hL.le)
    have eqn : L*(u/L)=u := by field_simp
    rw [neg_div,neg_mul_neg]; exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))).trans (m.trans_eq eqn)
  apply (mills_upper pos).trans
  apply (div_le_iff₀ pos).mpr
  apply pdf.trans
  have H := mul_le_mul_of_nonneg_left hv (show 0≤2*(stdPDF t/L)*Real.exp u from by
    have : 0 ≤ stdPDF t := gaussianPDFReal_nonneg ..; positivity)
  apply le_trans _ H
  apply le_of_eq; field_simp <;> ring

noncomputable def edgeCold {n : ℕ} (β L t u : ℝ) (z : Fin n → ℝ) :=
  ∑ i, (Iic (t-u/L)).indicator (fun x => Real.exp (β*L*(x-t))) (z i)

private theorem cold_mean (n : ℕ) {β L t u : ℝ} (hL : 0<L) (ht : t≤L) (hb : 1<β) (hu : 0≤u) :
    Integrable (edgeCold (n:=n) β L t u) (envLaw 1 n) ∧
    (∫ z,edgeCold β L t u z ∂envLaw 1 n)≤n*(stdPDF t/((β-1)*L)*Real.exp (-(β-1)*u)) := by
  let f := (Iic (t-u/L)).indicator (fun x => Real.exp (β*L*(x-t)))
  have hi : Integrable f (gaussianReal 0 1) := by
    apply Integrable.indicator _ measurableSet_Iic
    have e (x : ℝ) : Real.exp (β*L*(x-t)) = Real.exp (β*L*x)*Real.exp (-(β*L*t)) := by rw [←Real.exp_add]; congr 1; ring
    simp_rw [e]; exact (integrable_exp_mul_gaussianReal (β*L)).mul_const _
  have m (i : Fin n) := integrable_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (i:=i) hi
  refine ⟨integrable_finsetSum _ (fun i _ => m i),?_⟩
  change (∫ z : Fin n → ℝ, (∑ i, f (z i)) ∂envLaw 1 n)≤_
  unfold envLaw
  rw [integral_finsetSum univ (fun i _ => m i)]
  calc _ = (n:ℝ)*(∫ x,f x ∂gaussianReal 0 1) := by
             simp_rw [integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) hi.aestronglyMeasurable]
             simp
       _ ≤ _ := by
             apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
             dsimp only [f]; rw [integral_indicator measurableSet_Iic]
             exact edge_low_integral hL ht hb hu

/-- Any fixed precision and failure probability can be reached with a bounded count
    of hot experts. Cold tilted mass is normalized at an attained score level. -/
theorem rem_edge_certificate {β η ε : ℝ} (hb : 1<β) (he : 0<η) (hp : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, (envLaw 1 n).real {z |
      ¬ ∃ (t u : ℝ), (∃ i, t<z i) ∧ hits (t-u/extremeScale n) z≤K ∧
        edgeCold β (extremeScale n) t u z≤η} ≤ ε := by
  classical
  let c := Real.sqrt (2*Real.pi)
  have hc : 0<c := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  let p := ε/3
  have pp : 0<p := by dsimp [p]; positivity
  obtain ⟨v,hv,vpos⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds pp)).and (eventually_gt_atTop (0:ℝ))).exists
  let A := v*c/Real.exp (-2)
  have hA : 0<A := div_pos (mul_pos vpos hc) (Real.exp_pos _)
  let C := A/c/(β-1)
  have hC : 0<C := div_pos (div_pos hA hc) (sub_pos.mpr hb)
  obtain ⟨w,hw,wpos⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (div_pos (mul_pos pp he) hC))).and (eventually_gt_atTop (0:ℝ))).exists
  let u := w/(β-1)
  have up : 0<u := div_pos wpos (sub_pos.mpr hb)
  let K := 2*(A/c)*Real.exp u/p
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨K,kp,?_⟩
  filter_upwards [edge_center_scale hA,extremeScale_atTop.eventually_gt_atTop (4*u+1)] with n ht big
  let L := extremeScale n
  let t := edgeCenter A n
  rcases ht with ⟨one,lo,hi,ratio⟩
  have lpos : 0<L := zero_lt_one.trans_le one
  have tpos : 0≤t := by change 3*L/4≤t at lo; linarith
  have width : L/2≤t-u/L := by
    have le : u/L≤u := div_le_self up.le one
    change 3*L/4≤t at lo; change 4*u+1<L at big; linarith
  change (n:ℝ)*stdPDF t/L=A/c at ratio
  let X := {z : Fin n → ℝ | ∀ i, z i≤t}
  let Y := {z : Fin n → ℝ | K≤hits (t-u/L) z}
  let Z := {z : Fin n → ℝ | η≤edgeCold β L t u z}
  have ex : (envLaw 1 n).real X≤p := by
    apply (empty_prob n t).trans; apply le_trans _ hv.le; apply Real.exp_le_exp.mpr
    have J := mul_le_mul_of_nonneg_left (edge_tail_lower tpos one hi) (Nat.cast_nonneg n)
    have eqn : (n:ℝ)*(stdPDF t*Real.exp (-2)/L)=v := by
      calc _ = ((n:ℝ)*stdPDF t/L)*Real.exp (-2) := by ring
           _ = _ := by rw [ratio]; dsimp [A]; field_simp
    rw [eqn] at J; linarith
  have ey : (envLaw 1 n).real Y≤p := by
    have M := hit_moments n 1 (t-u/L)
    have H := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw 1 n) (f:=hits (t-u/L))
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      (M.2.2.integrable (by norm_num)) K
    rw [M.1] at H
    have H' := mul_le_mul_of_nonneg_left (hot_mean lpos up.le hi width) (Nat.cast_nonneg n)
    have eqn : (n:ℝ)*(2*(stdPDF t/L)*Real.exp u)=K*p := by
      calc _ = 2*((n:ℝ)*stdPDF t/L)*Real.exp u := by ring
           _ = _ := by rw [ratio]; dsimp [K]; field_simp
    exact (mul_le_mul_iff_right₀ kp).mp ((H.trans H').trans_eq eqn)
  have ez : (envLaw 1 n).real Z≤p := by
    have M := cold_mean n lpos hi hb up.le
    have H := mul_meas_ge_le_integral_of_nonneg (μ:=envLaw 1 n) (f:=edgeCold β L t u)
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) M.1 η
    have eqn : (n:ℝ)*(stdPDF t/((β-1)*L)*Real.exp (-(β-1)*u))=C*Real.exp (-w) := by
      rw [show -(β-1)*u= -w by dsimp [u]; field_simp]
      dsimp only [C]; rw [←ratio,div_mul_eq_div_div]; ring
    have J := (H.trans M.2).trans_eq eqn
    have hh := (lt_div_iff₀ hC).mp hw
    change η*(envLaw 1 n).real Z≤C*Real.exp (-w) at J
    exact (mul_le_mul_iff_right₀ he).mp (show η*(envLaw 1 n).real Z≤η*p by linarith)
  apply (measureReal_mono (μ:=envLaw 1 n) (s₂:=X ∪ Y ∪ Z) (by
    intro z h; by_contra hmem; rw [mem_union,mem_union,not_or,not_or] at hmem
    have hex : ∃ i, t<z i := by simpa [X] using hmem.1.1
    exact h ⟨t,u,hex,le_of_not_ge hmem.1.2,le_of_not_ge hmem.2⟩)).trans
  have total : p+p+p=ε := by dsimp [p]; ring
  rw [←total]; exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ex ey)) ez)
end MoeStraggler
