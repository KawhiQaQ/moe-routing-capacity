module
public import MoeStraggler.CappedTransition
public import MoeStraggler.CrossoverRisk

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Finset

/-- The actual probability averages the capped router's conditional token law over
    the Gaussian batch context. Its event concerns the realized integer drop count. -/
noncomputable def dropProbability {d : ℕ} (a b : NNReal) (g : ShortestRouter d)
    (B : ℕ → ℕ) (θ : ℝ) (event : ℕ → ℕ → Prop) [DecidableRel event] (n : ℕ) : ℝ :=
  ∫ u,gaussianCapped b g B θ (fun j k => if event j k then 1 else 0) ⟨n,u⟩ ∂envLaw a n

private theorem average_capped {a b : NNReal} (hb : 0 < b) {d : ℕ} (g : ShortestRouter d)
    (B : ℕ → ℕ) (θ : ℝ) (f : ℕ → ℕ → ℝ) (f0 : ∀ n k,0 ≤ f n k) (f1 : ∀ n k,f n k ≤ 1)
    (lim : Tendsto (gaussianCapped b g B θ f) (typical a) (𝓝 0)) :
    Tendsto (fun n => ∫ u,gaussianCapped b g B θ f ⟨n,u⟩ ∂envLaw a n) atTop (𝓝 0) := by
  apply small_bounded_mean _ _ _ _ _ lim
  · intro n
    let W := fun (u : Fin n → ℝ) => @choiceWeight n d (conditionalWinner b u)
    have wm (o) : Measurable (fun u => W u o) := by
      apply Finset.measurable_fun_prod; intro j _
      exact measurable_heterogeneous_winner id (fun i => measurable_pi_apply i) (fun _ => b) (o j)
    let G := onNatLoads (g.choose n)
    let C := slots B θ n
    have aux (m x k) : Measurable (fun u => cappedEval (W u) G C (f n) m x k) := by
      induction m generalizing x k with
      | zero => exact measurable_const
      | succ m ih =>
        apply Finset.measurable_fun_sum; intro o _; apply (wm o).mul
        by_cases ok : x (G x o)<C <;> simp only [ok,ite_true,ite_false] <;> apply ih
    exact aux (B n) 0 0
  · intro x
    let w := @choiceWeight x.1 d (conditionalWinner b x.2)
    have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => measureReal_nonneg
    have aux (m y k) : 0 ≤ cappedEval w (onNatLoads (g.choose x.1)) (slots B θ x.1) (f x.1) m y k := by
      induction m generalizing y k with
      | zero => exact f0 _ _
      | succ m ih => apply sum_nonneg; intro o _; apply mul_nonneg (wp o); split <;> apply ih
    exact aux _ _ _
  · filter_upwards [eventually_gt_atTop 0] with n hn u
    let w := @choiceWeight n d (conditionalWinner b u)
    have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => measureReal_nonneg
    have w1 : ∑ o,w o=1 := by simpa [w,mass,gaussian_winner_total hn hb u] using iid_cut_identity (d:=d) (conditionalWinner b u) univ
    exact (capped_compare w wp _ _ (f n) (fun _ => 1) _ _ _ (fun j _ _ => f1 n j)).trans_eq (capped_const w w1 ..)

/-- All three open phases for a single fully specified Gaussian capped d-choice
    accelerator. For intermediate capacity both the relative loss and the probability
    of no loss vanish. The outer probability includes context and token randomness. -/
theorem joint_drop_phases {a b : NNReal} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {d : ℕ} (hd : 2 ≤ d) (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop,n ≤ B n)
    {θ ε : ℝ} (ep : 0 < ε) :
    let z := (d:ℝ)*a/(d-1+a)
    let P := fun (e : ℕ → ℕ → Prop) [DecidableRel e] => dropProbability a b g B θ e
    (θ<a → Tendsto (P (fun n k => (k:ℝ)/B n ≤ 1-ε)) atTop (𝓝 0)) ∧
    ((a:ℝ)<θ ∧ θ<z → Tendsto (P (fun n k => ε ≤ (k:ℝ)/B n)) atTop (𝓝 0) ∧
      Tendsto (P (fun _ k => k=0)) atTop (𝓝 0)) ∧
    (z<θ → Tendsto (P (fun _ k => 0<k)) atTop (𝓝 0)) := by
  have Bp : ∀ᶠ n in atTop,0 < B n := by filter_upwards [hB,eventually_gt_atTop 0] with n h hn; exact hn.trans_le h
  have lift (e : ℕ → ℕ → Prop) [DecidableRel e]
      (H : Tendsto (gaussianCapped b g B θ (fun n k => if e n k then 1 else 0)) (typical a) (𝓝 0)) :
      Tendsto (dropProbability a b g B θ e) atTop (𝓝 0) := by
    unfold dropProbability
    apply average_capped hb g B θ (fun n k => if e n k then 1 else 0) _ _ H
    all_goals intro n k; split <;> norm_num
  constructor
  · intro low; exact lift _ (capped_gaussian_collapse hb hab (by omega : 0<d) g B Bp low ep)
  constructor
  · rintro ⟨low,high⟩
    exact ⟨lift _ (capped_gaussian_dilute hb hab (by omega : 0<d) g B hB low ep),
      lift _ (capped_gaussian_positive ha hb hab hd g B hB high)⟩
  · intro high; exact lift _ (capped_gaussian_zero ha hb hab hd g B hB high)
end MoeStraggler
