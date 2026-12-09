module
public import MoeStraggler.Overload

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

private theorem discrete_chord (W : ℕ → ℝ) (hW : Monotone (fun k => W (k+1)-W k))
    {L H k : ℕ} {A C : ℝ} (hL : L ≤ k) (hH : k ≤ H)
    (left : W L ≤ A*L+C) (right : W H ≤ A*H+C) : W k ≤ A*k+C := by
  by_cases h : A ≤ W (k+1)-W k
  · have mono : ∀ j ≥ k, W k-A*k ≤ W j-A*j := by
      intro j hj; induction j, hj using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have hinc := hW hi
        dsimp at hinc; push_cast; linarith
    linarith [mono H hH]
  · have mono : ∀ j ≥ L, j ≤ k → W j-A*j ≤ W L-A*L := by
      intro j hj; induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih =>
        intro hle
        have hi : i ≤ k := by omega
        have hinc := hW hi
        dsimp at hinc; push_cast; linarith [ih hi]
    linarith [mono k hL le_rfl]

/-- Arbitrary discrete-convex symmetric trapped mass. An indivisible budget
    needs only the empty, light and full cuts, even with a drop allowance. -/
theorem symmetric_integer_loss (v : Finset ι) (l u m : ℕ) (hv : v.card = l+u) (hm : 1 ≤ m)
    (W : ℕ → ℝ) (hW : Monotone (fun k => W (k+1)-W k)) {c D : ℝ} (hc : 0 ≤ c) :
    (∃ n : ι → ℕ, (∀ i ∈ v, 1 ≤ n i) ∧ (∑ i ∈ v, n i) ≤ m*v.card+u ∧
      ∀ s ⊆ v, W s.card ≤ c*(∑ i ∈ s, (n i:ℝ))+D) ↔
    W 0 ≤ D ∧ W l ≤ c*(m*l)+D ∧ W v.card ≤ c*(m*v.card+u)+D := by
  classical
  constructor
  · rintro ⟨n,_,budget,cuts⟩
    obtain ⟨s,hs,he,hn⟩ := light_cut v n l u m hv budget
    have hsmall := cuts s hs; rw [he] at hsmall
    have h₁ : (∑ i ∈ s, (n i:ℝ)) ≤ (m:ℝ)*l := by exact_mod_cast hn
    have h₂ : (∑ i ∈ v, (n i:ℝ)) ≤ (m:ℝ)*v.card+u := by exact_mod_cast budget
    refine ⟨by simpa using cuts ∅ (empty_subset _), ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left h₁ hc]
    · linarith [mul_le_mul_of_nonneg_left h₂ hc, cuts v (Subset.rfl)]
  · rintro ⟨hD,hL,hH⟩
    obtain ⟨t, ht, hn⟩ := exists_subset_card_eq (s:=v) (show u ≤ v.card by omega)
    let n := fun i => m + (if i ∈ t then 1 else 0)
    have count (s : Finset ι) : ∑ i ∈ s, n i = m*s.card+(s∩t).card := by simp [n,sum_add_distrib,Nat.mul_comm]
    refine ⟨n,fun i _ => by dsimp [n]; omega,by rw [count,inter_eq_right.mpr ht,hn],?_⟩
    intro s hs
    have count' : (∑ i ∈ s, (n i:ℝ)) = m*(s.card:ℝ)+(s∩t).card := by exact_mod_cast count s
    rw [count']
    have hv' : (v.card:ℝ) = l+u := by exact_mod_cast hv
    have hk : (s.card:ℝ) ≤ v.card := by exact_mod_cast card_le_card hs
    by_cases hl : s.card ≤ l
    · have h := discrete_chord W hW (Nat.zero_le s.card) hl
        (show W 0 ≤ (c*m)*(0:ℕ)+D by simpa using hD)
        (show W l ≤ (c*m)*l+D by linarith)
      nlinarith [mul_nonneg hc (show (0:ℝ) ≤ (s∩t).card by positivity)]
    · have cL : W l ≤ (c*(m+1))*l+(D-c*l) := by nlinarith
      have cH : W v.card ≤ (c*(m+1))*v.card+(D-c*l) := by
        have := congrArg (fun x : ℝ => c*x) hv'; nlinarith
      have h := discrete_chord W hW (le_of_not_ge hl) (card_le_card hs) cL cH
      have hu := card_le_card (union_subset hs ht)
      have hi := card_union_add_card_inter s t
      have hbound : (s.card:ℝ) ≤ (s∩t).card + l := by exact_mod_cast (show s.card ≤ (s∩t).card+l by omega)
      nlinarith [mul_le_mul_of_nonneg_left hbound hc]

/-- A uniform d-subset is trapped in S in precisely choose(|S|,d) cases. -/
theorem distinct_trapped_count (v s : Finset ι) (hs : s ⊆ v) (d : ℕ) :
    ((v.powersetCard d).filter (fun t => t ⊆ s)).card = s.card.choose d := by
  have eqn : ((v.powersetCard d).filter (fun t => t ⊆ s)) = s.powersetCard d := by
    ext t
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
  rw [eqn,card_powersetCard]

/-- For exchangeable candidate sets, condition on their number of distinct
    labels. Weights include division by choose(h,d). Repetitions or dependence
    in the original tuple therefore require no independent-choice assumption. -/
theorem mixture_cut_convex (sizes : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ d ∈ sizes, 0 ≤ w d) :
    let W := fun k : ℕ => ∑ d ∈ sizes, w d * k.choose d
    Monotone (fun k => W (k+1) - W k) := by
  intro W i j hij
  dsimp [W]
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add]
    have hh : ((i.choose d : ℕ):ℝ) ≤ j.choose d := by exact_mod_cast Nat.choose_le_choose d hij
    linarith [mul_le_mul_of_nonneg_left hh (hw _ hd)]

end MoeStraggler
