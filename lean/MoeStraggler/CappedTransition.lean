module
public import MoeStraggler.CappedGaussian

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory

private theorem peak_probabilities {n d : ℕ} (hn : 0 < n) {b : NNReal} (hb : 0 < b) (u : Fin n → ℝ)
    (g : ShortestRouter d) (B C : ℕ) :
    let w := @choiceWeight n d (conditionalWinner b u)
    let greedy := g.choose n
    cappedEval w (onNatLoads greedy) C (fun k => if k=0 then 1 else 0) B 0 0 =
      rollout w greedy 0 (fun y => if ∀ i,y i ≤ C then 1 else 0) B 0 ∧
    cappedEval w (onNatLoads greedy) C (fun k => if 0<k then 1 else 0) B 0 0 =
      rollout w greedy 0 (fun y => if ∃ i,(C:ℝ)<y i then 1 else 0) B 0 := by
  let w := @choiceWeight n d (conditionalWinner b u)
  have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => measureReal_nonneg
  have w1 : ∑ o,w o=1 := by simpa [w,mass,gaussian_winner_total hn hb u] using iid_cut_identity (d:=d) (conditionalWinner b u) univ
  have H := capped_no_drop w wp w1 (g.choose n) C B 0 (fun _ => Nat.zero_le _)
  simp only [Pi.zero_apply,Nat.cast_zero] at H
  refine ⟨H,?_⟩
  rw [capped_any_drop w wp w1,H]
  exact (sub_eq_iff_eq_add).mpr ((rollout_peak_compl w w1 (g.choose n) (C:ℝ) B 0).symm.trans (add_comm ..))

/-- The probability of escaping all drops tends to zero below the multi-choice
    straggler line, with literal per-lane integer slot counts. -/
theorem capped_gaussian_positive {a b : NNReal} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {d : ℕ} (hd : 2 ≤ d) (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop,n ≤ B n)
    {θ : ℝ} (low : θ < (d:ℝ)*a/(d-1+a)) :
    Tendsto (gaussianCapped b g B θ (fun _ j => if j=0 then 1 else 0)) (typical a) (𝓝 0) := by
  let z := (d:ℝ)*a/(d-1+a)
  let ε := (z-θ)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr low)
  have peak := gaussian_empirical_multichoice ha hb hab hd B hB g.choose g.legal g.best ep
  apply squeeze_zero' _ _ peak
  all_goals filter_upwards [(typical_size a).eventually_gt_atTop 1] with x hn
  all_goals let p := conditionalWinner b x.2
  all_goals let w := @choiceWeight x.1 d p
  all_goals have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => measureReal_nonneg
  all_goals have eqn := (peak_probabilities (Nat.zero_lt_one.trans hn) hb x.2 g (B x.1) (slots B θ x.1)).1
  · exact eqn.ge.trans' (rollout_pos w wp _ _ (fun _ => by split <;> norm_num) _ _)
  · let N : ℝ := x.1
    let M : ℝ := B x.1
    have N1 : 1 ≤ N := (Nat.one_lt_cast.mpr hn).le
    have M0 : 0 ≤ M := Nat.cast_nonneg _
    have cap : (slots B θ x.1:ℝ) ≤ M*N^(z-ε-1) := by
      exact (Nat.floor_le (mul_nonneg M0 (Real.rpow_nonneg (zero_le_one.trans N1) _))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le N1 (by dsimp [ε]; linarith [show θ<z from low])) M0)
    have hh := rollout_le w wp (g.choose x.1) (fun y => if ∀ i,y i ≤ (slots B θ x.1:ℝ) then 1 else 0)
      (fun y => if ∀ i,y i ≤ M*N^(z-ε-1) then 1 else 0) (by
        intro y; split_ifs with h h' h' <;> try norm_num
        exact h' (fun i => (h i).trans cap)) (B x.1) 0
    apply eqn.le.trans; apply hh.trans
    exact le_add_of_nonneg_left (rollout_pos w wp _ _ (fun _ => by split <;> norm_num) _ _)

/-- Above the multi-choice straggler line the probability of even one dropped
    integer token tends to zero in the same simultaneous E,B limit. -/
theorem capped_gaussian_zero {a b : NNReal} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {d : ℕ} (hd : 2 ≤ d) (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop,n ≤ B n)
    {θ : ℝ} (high : (d:ℝ)*a/(d-1+a) < θ) :
    Tendsto (gaussianCapped b g B θ (fun _ j => if 0<j then 1 else 0)) (typical a) (𝓝 0) := by
  let z := (d:ℝ)*a/(d-1+a)
  let ε := (θ-z)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr high)
  have D : (2:ℝ) ≤ d := by exact_mod_cast hd
  have zp : 0 < z := div_pos (mul_pos (by linarith) ha) (by linarith [show 0<(a:ℝ) from ha])
  have lt : z+ε < θ := by dsimp [ε]; linarith [show z<θ from high]
  have peak := gaussian_empirical_multichoice ha hb hab hd B hB g.choose g.legal g.best ep
  apply squeeze_zero' _ _ peak
  all_goals filter_upwards [(typical_size a).eventually_gt_atTop 0,(typical_size a).eventually hB,
    (typical_size a).eventually (shifted_cap B hB (add_pos zp ep) lt)] with x hn h cap
  all_goals let p := conditionalWinner b x.2
  all_goals let w := @choiceWeight x.1 d p
  all_goals have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => measureReal_nonneg
  all_goals have eqn := (peak_probabilities hn hb x.2 g (B x.1) (slots B θ x.1)).2
  · exact eqn.ge.trans' (rollout_pos w wp _ _ (fun _ => by split <;> norm_num) _ _)
  · let N : ℝ := x.1
    let M : ℝ := B x.1
    have Mp : 0 < M := Nat.cast_pos.mpr (hn.trans_le h)
    have c : M*N^(z+ε-1) ≤ (slots B θ x.1:ℝ) := by rw [mul_comm M]; exact (le_div_iff₀ Mp).mp cap
    have hh := rollout_le w wp (g.choose x.1) (fun y => if ∃ i,(slots B θ x.1:ℝ)<y i then 1 else 0)
      (fun y => if ∃ i,M*N^(z+ε-1) ≤ y i then 1 else 0) (by
        intro y; split_ifs with h h' h' <;> try norm_num
        obtain ⟨i,hi⟩ := h; exact h' ⟨i,c.trans hi.le⟩) (B x.1) 0
    apply eqn.le.trans; apply hh.trans
    exact le_add_of_nonneg_right (rollout_pos w wp _ _ (fun _ => by split <;> norm_num) _ _)
end MoeStraggler
