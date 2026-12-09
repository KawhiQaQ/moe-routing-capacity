module
public import MoeStraggler.NormalizedGate

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

/-- iid token draws conditional on any categorical router. -/
noncomputable def categorical {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0≤p i) (h : ∑ i, p i=1) :
    PMF (Fin n) := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),h]; simp)

noncomputable def tokenCount {n B : ℕ} (i : Fin n) (ω : Fin B → Fin n) : ℝ :=
  ∑ j, if ω j=i then (1:ℝ) else 0

private theorem token_tilt {n B : ℕ} (μ : Measure (Fin n)) [IsProbabilityMeasure μ]
    (i : Fin n) (a : ℝ) :
    (∫ ω, Real.exp (a*tokenCount (B:=B) i ω) ∂Measure.pi (fun _ => μ)) =
      (1+μ.real {i}*(Real.exp a-1))^B := by
  let f := fun k : Fin n => if k=i then Real.exp a else 1
  have eqf (ω : Fin B → Fin n) : Real.exp (a*tokenCount i ω) = ∏ j, f (ω j) := by
    rw [tokenCount,mul_sum,Real.exp_sum]; apply prod_congr rfl; intro j _
    by_cases hh : ω j=i <;> simp [f,hh]
  have single : (∫ k, f k ∂μ)=1+μ.real {i}*(Real.exp a-1) := by
    have eqn : f = fun k => 1+({i} : Set (Fin n)).indicator (fun _ => Real.exp a-1) k := by
      ext k; by_cases hh : k=i <;> simp [f,hh,Set.indicator]
    rw [eqn,integral_add (integrable_const _) ((integrable_const _).indicator (measurableSet_singleton i)),
      integral_indicator (measurableSet_singleton _),setIntegral_const,integral_const]
    simp [smul_eq_mul]
  simp_rw [eqf]; rw [integral_fintype_prod_eq_pow,single,Fintype.card_fin]

private theorem token_markov {n B : ℕ} (μ : Measure (Fin n)) [IsProbabilityMeasure μ]
    (i : Fin n) (a t : ℝ) :
    (Measure.pi (fun _ : Fin B => μ)).real {ω | t ≤ a*tokenCount i ω} ≤
      Real.exp (-t)*(1+μ.real {i}*(Real.exp a-1))^B := by
  let P := Measure.pi (fun _ : Fin B => μ)
  let Y := fun ω : Fin B → Fin n => Real.exp (a*tokenCount i ω)
  have hi : Integrable Y P := Integrable.of_finite
  have bound := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=Y) (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi (Real.exp t)
  have events : {ω : Fin B → Fin n | Real.exp t ≤ Y ω} = {ω | t ≤ a*tokenCount i ω} := by ext; simp [Y]
  rw [events] at bound
  change _ ≤ ∫ ω, Real.exp (a*tokenCount i ω) ∂P at bound
  rw [show (∫ ω, Real.exp (a*tokenCount i ω) ∂P) = _ from token_tilt μ i a] at bound
  have H := mul_le_mul_of_nonneg_left bound (Real.exp_pos (-t)).le
  rwa [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at H

/-- Simultaneous relative-frequency control down to a selectable resolution h.
    Uniform over skewed categorical probabilities, expert count and batch size. -/
theorem token_sampling_envelope {n B : ℕ} (μ : Measure (Fin n)) [IsProbabilityMeasure μ]
    {h : ℝ} (hh : 0≤h) :
    (Measure.pi (fun _ : Fin B => μ)).real {ω | ¬∀ i,
      tokenCount i ω ≤ 2*B*max h (μ.real {i}) ∧
      (h ≤ μ.real {i} → B*μ.real {i}/2 ≤ tokenCount i ω)} ≤
      2*n*Real.exp (-(B:ℝ)*h/8) := by
  let P := Measure.pi (fun _ : Fin B => μ)
  let p := fun i : Fin n => μ.real {i}
  let A := fun i (ω : Fin B → Fin n) => ¬(tokenCount i ω ≤ 2*B*max h (p i) ∧
    (h≤p i → B*p i/2 ≤ tokenCount i ω))
  have per (i : Fin n) : P.real {ω | A i ω} ≤ 2*Real.exp (-(B:ℝ)*h/8) := by
    let m := max h (p i)
    let L := Real.log 2
    have hL : 0≤L := Real.log_nonneg (by norm_num)
    have eL : Real.exp L=2 := Real.exp_log (by norm_num)
    have hm : p i ≤ m := le_max_right _ _
    have hm' : h ≤ m := le_max_left _ _
    have hpos : 0≤p i := measureReal_nonneg
    have hp1 : p i≤1 := measureReal_le_one
    have bound (s t : ℝ) (hbase : 0 ≤ 1+p i*(Real.exp s-1)) :
        P.real {ω | t ≤ s*tokenCount i ω} ≤ Real.exp (-t+(B:ℝ)*(p i*(Real.exp s-1))) := by
      apply (token_markov μ i s t).trans
      rw [Real.exp_add,Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (p i*(Real.exp s-1))]) _
    let U := {ω : Fin B → Fin n | L*(2*B*m) ≤ L*tokenCount i ω}
    let V := {ω : Fin B → Fin n | h≤p i ∧ -L*((B:ℝ)*p i/2) ≤ -L*tokenCount i ω}
    have hi : P.real U ≤ Real.exp (-(B:ℝ)*h/8) := by
      apply (bound L _ (by rw [eL]; linarith)).trans
      apply Real.exp_le_exp.mpr; rw [eL]
      calc _ ≤ (B:ℝ)*(-2*L*m+m) := by nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B)]
           _ ≤ (B:ℝ)*(-h/8) := by
             apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
             nlinarith [mul_nonneg (by dsimp [L]; linarith [Real.log_two_gt_d9] : 0≤2*L-1-1/8) (hh.trans hm')]
           _ = _ := by ring
    have lo : P.real V ≤ Real.exp (-(B:ℝ)*h/8) := by
      by_cases hp : h≤p i
      · apply (measureReal_mono (μ:=P) (show V ⊆ {ω | -L*((B:ℝ)*p i/2) ≤ -L*tokenCount i ω} from fun _ e => e.2)).trans
        apply (bound (-L) _ (by rw [Real.exp_neg,eL]; linarith)).trans
        apply Real.exp_le_exp.mpr; rw [Real.exp_neg,eL]
        calc _ = (B:ℝ)*(L*p i/2-p i/2) := by ring
             _ ≤ (B:ℝ)*(-h/8) := by
               apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
               nlinarith [mul_nonneg (by dsimp [L]; linarith [Real.log_two_lt_d9] : 0≤3/4-L) hpos]
             _ = _ := by ring
      · simp [V,hp,Real.exp_nonneg]
    have sub : {ω | A i ω} ⊆ U ∪ V := by
      intro ω hA; by_cases hu : tokenCount i ω ≤ 2*B*m
      · right; by_contra hV; apply hA
        refine ⟨hu,?_⟩; intro hp
        by_contra! H; exact hV ⟨hp,mul_le_mul_of_nonpos_left H.le (neg_nonpos.mpr hL)⟩
      · left; exact mul_le_mul_of_nonneg_left (le_of_not_ge hu) hL
    exact ((measureReal_mono (μ:=P) sub).trans (measureReal_union_le _ _)).trans (by linarith)
  apply (measureReal_mono (μ:=P) (s₂:=(⋃ i, {ω | A i ω})) (by
    intro ω hb; simp only [Set.mem_iUnion,Set.mem_ofPred_eq]; by_contra! hg; exact hb fun i => hg i)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  exact (sum_le_sum (fun i _ => per i)).trans_eq (by simp; ring)

end MoeStraggler
