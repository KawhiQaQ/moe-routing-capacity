module
public import MoeStraggler.CriticalTruncation
public import MoeStraggler.CriticalGeometry

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

/-- At the first freezing point for three choices, the maximizing cardinality is
    not tight. A strictly positive probability works simultaneously for every
    proposed finite bound; each bound has its own sufficiently large dimension. -/
theorem rem_critical_three_not_tight :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, δ ≤ (envLaw 1 n).real {u |
      ∀ S : Finset (Fin n), hallRoot 3 (remGate (2/3) ⟨n,u⟩)=
        mass (remGate (2/3) ⟨n,u⟩) S/(S.card:ℝ)^(1/3:ℝ) → K<S.card} := by
  classical
  refine ⟨Real.exp (-(4*edgeIntensity))/2,by positivity,?_⟩
  intro K
  have hv : 0 ≤ criticalWindow K := Real.log_nonneg (by have H := Nat.cast_nonneg (α:=ℝ) K; linarith)
  filter_upwards [trunc_edge_cost (A:=edgeIntensity) (by norm_num),trunc_edge_counts (A:=edgeIntensity) (by norm_num) hv,
    eventually_gt_atTop 0] with n cost counts hn
  let t := truncEdge edgeIntensity n
  let μ := truncLaw t
  let P := Measure.pi (fun _ : Fin n => μ)
  let g := edgeDepth n t
  let V := criticalWindow K
  let B := {u : Fin n → ℝ | ∀ S : Finset (Fin n), hallRoot 3 (remGate (2/3) ⟨n,u⟩)=
    mass (remGate (2/3) ⟨n,u⟩) S/(S.card:ℝ)^(1/3:ℝ) → K<S.card}
  have F0 : (gaussianReal 0 1) (Iic t) ≠ 0 := by
    intro h; have H := cost.1; change 0 < ((gaussianReal 0 1) (Iic t)).toReal at H; simp [h] at H
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure F0
  have gM : Measurable g := by change Measurable (fun x : ℝ => extremeScale n*(t-x)/3); fun_prop
  have h := critical_count_event μ gM hv counts
  have suppt : ∀ᵐ u ∂P, ∀ i, 0 ≤ g (u i) := by
    apply eventually_all.mpr; intro i
    have marginal : ∀ᵐ x ∂μ,x∈Iic t := ae_cond_mem measurableSet_Iic
    filter_upwards [(Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=i)).eventually marginal] with u hu
    change 0 ≤ extremeScale n*(t-u i)/3
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hu)) (by norm_num)
  have pb : 1/2 ≤ P.real B := by
    apply h.trans; apply ENNReal.toReal_mono (measure_ne_top P B); apply measure_mono_ae
    filter_upwards [suppt] with u hz
    rintro ⟨err,count⟩ S active
    obtain ⟨T,better⟩ := critical_cut_comparison (g ∘ u) hz K err count
    by_contra! small
    have comparison := better S small
    let p := remGate (2/3) ⟨n,u⟩
    let w := fun i => Real.exp (-2*g (u i))
    let L := extremeScale n
    let R := Real.exp ((2/3)*L*t)/remPartition (2/3) u
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have rp : 0 < R := div_pos (Real.exp_pos _) (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)
    have rel (i) : p i=w i*R := by
      dsimp only [p,remGate,w,R,g,edgeDepth,L]
      rw [←mul_div_assoc,←Real.exp_add]; congr 2; ring
    have rate (U : Finset (Fin n)) : mass p U/(U.card:ℝ)^(1/3:ℝ)=
        (mass w U/(U.card:ℝ)^(1/3:ℝ))*R := by
      unfold mass; simp_rw [rel]; rw [←sum_mul]; ring
    have best := le_sup' (fun U : Finset (Fin n) => mass p U/(U.card:ℝ)^(1/3:ℝ)) (mem_univ T)
    change mass p T/(T.card:ℝ)^(1/3:ℝ) ≤ hallRoot 3 p at best
    rw [active,rate,rate] at best
    exact (mul_lt_mul_of_pos_right comparison rp).not_ge best
  have H := mul_le_mul cost.2 pb (by norm_num) (pow_nonneg (measureReal_nonneg (μ:=gaussianReal 0 1) (s:=Iic t)) n)
  apply le_trans _ (trunc_product_le n t B)
  simpa only [div_eq_mul_inv,one_mul] using H
end MoeStraggler
