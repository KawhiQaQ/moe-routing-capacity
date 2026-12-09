module
public import MoeStraggler.ObservedPhases
public import MoeStraggler.RoutingConsequences

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

theorem count_total {n B : ℕ} (ω : Fin B → Fin n) : ∑ i, tokenCount i ω = (B:ℝ) := by
  simp only [tokenCount]; rw [sum_comm]; simp

private theorem count_mean {n B : ℕ} (μ : Measure (Fin n)) [IsProbabilityMeasure μ] (i : Fin n) :
    (∫ ω : Fin B → Fin n, tokenCount i ω ∂Measure.pi (fun _ => μ)) = B*μ.real {i} := by
  let f := ({i} : Set (Fin n)).indicator (fun _ => (1:ℝ))
  have eqn (ω : Fin B → Fin n) : tokenCount i ω = ∑ j, f (ω j) := by
    unfold tokenCount; apply sum_congr rfl; intro j _
    by_cases h : ω j=i <;> simp [f,Set.indicator,h]
  simp_rw [eqn]
  rw [integral_finsetSum _ (fun j _ => (Integrable.of_finite : Integrable (fun ω : Fin B → Fin n => f (ω j)) _))]
  have m (j : Fin B) : (∫ ω : Fin B → Fin n, f (ω j) ∂Measure.pi (fun _ => μ))=μ.real {i} :=
    (integral_comp_eval (μ:=fun _ : Fin B => μ) (i:=j) (by exact AEStronglyMeasurable.of_discrete)).trans
      (integral_indicator_one (measurableSet_singleton i))
  simp only [m,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem loss_split {ι : Type*} [Fintype ι] (p : ι → ℝ) {C : ℝ} (h : ∑ i, p i=1) :
    (∑ i, min (p i) C) = 1-∑ i, max 0 (p i-C) := by
  rw [←h,←sum_sub_distrib]; apply sum_congr rfl; intro i _
  rcases le_total (p i) C with H|H
  · simp [min_eq_left H,max_eq_left (sub_nonpos.mpr H)]
  · rw [min_eq_right H,max_eq_right (sub_nonneg.mpr H)]; ring

/-- Bulk collapse for actual token counts, for any eventually nonempty batch size.
    Concavity of served mass bounds its empirical expectation by its fluid value. -/
theorem empirical_bulk_collapse {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (hθ : θ<a)
    (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 0<B n) :
    Tendsto (empiricalLoss (B:=B) θ) (sampled a hb B) (𝓝 1) := by
  have proj := sampled_environment a hb B
  have size := (typical_size a).comp proj
  have norm {x : Environment} (ω : Fin (B x.1) → Fin x.1) (hn : 0<B x.1) :
      ∑ i, observed (B:=B) ⟨x,ω⟩ i=1 := by
    simp only [observed,←sum_div,count_total]; exact div_self (Nat.cast_ne_zero.mpr hn.ne')
  apply tendsto_order.mpr; constructor
  · intro r hr
    have lim : Tendsto (fun x : Environment => (1-lostMass b θ x)/(1-r)) (typical a) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (gaussian_bulk_collapse hb hab hθ)).div_const (1-r)
    change Tendsto _ _ _
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ lim
    filter_upwards [(typical_size a).eventually_gt_atTop 0,(typical_size a).eventually hB] with x hn hBn
    let p := conditionalWinner b x.2
    let μ := (categorical p (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2)).toMeasure
    let P := Measure.pi (fun _ : Fin (B x.1) => μ)
    let C := (x.1:ℝ)^(θ-1)
    let F := fun (ω : Fin (B x.1) → Fin x.1) i => observed (B:=B) ⟨x,ω⟩ i
    let G := fun ω => ∑ i, min (F ω i) C
    have eqG (ω) : G ω=1-empiricalLoss (B:=B) θ ⟨x,ω⟩ := loss_split _ (norm _ hBn)
    have atom (i) : μ.real {i} = p i := by
      dsimp [μ,measureReal_def]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact ENNReal.toReal_ofReal measureReal_nonneg
    have m (i : Fin x.1) : (∫ ω, F ω i ∂P)=p i := by
      dsimp [F,observed,P]; rw [integral_div,count_mean,atom]; field_simp
    have each (i : Fin x.1) : (∫ ω, min (F ω i) C ∂P) ≤ min (p i) C := by
      apply le_min
      · rw [←m]; exact integral_mono Integrable.of_finite Integrable.of_finite fun _ => min_le_left _ _
      · have H := integral_mono (μ:=P) (f:=fun ω => min (F ω i) C) (g:=fun _ => C)
          Integrable.of_finite (integrable_const _) (fun _ => min_le_right _ _)
        simpa using H
    have bound : (∫ ω, G ω ∂P) ≤ 1-lostMass b θ x := by
      have int (i : Fin x.1) : Integrable (fun ω => min (F ω i) C) P := Integrable.of_finite
      dsimp only [G]; apply le_trans (le_of_eq (integral_finsetSum (univ : Finset (Fin x.1)) (fun i _ => int i)))
      exact (sum_le_sum fun i _ => each i).trans_eq (loss_split p (gaussian_winner_total hn hb x.2))
    have pos (ω) : 0≤G ω := by
      apply sum_nonneg; intro i _; apply le_min _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    have H := mul_meas_ge_le_integral_of_nonneg (μ:=P) (Eventually.of_forall pos) Integrable.of_finite (1-r)
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    unfold conditionalTokens; simp only [hn,dite_true]
    change P.real {ω | ¬r<empiricalLoss θ (⟨x,ω⟩ : BatchSample B)}*(1-r) ≤ _
    rw [mul_comm]
    have eqn : {ω | ¬r<empiricalLoss θ (⟨x,ω⟩ : BatchSample B)} = {ω | 1-r≤G ω} := by
      ext ω; simp only [Set.mem_ofPred_eq,eqG,not_lt]; constructor <;> intro H <;> linarith
    rw [eqn]; exact H.trans bound
  · intro r hr; filter_upwards [size.eventually hB] with y h
    have H := loss_split (C:=(y.1.1:ℝ)^(θ-1)) (observed y) (norm y.2 h)
    have hp : 0≤∑ i, min (observed y i) ((y.1.1:ℝ)^(θ-1)) :=
      sum_nonneg fun i _ => le_min (div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    unfold empiricalLoss; linarith

end MoeStraggler
