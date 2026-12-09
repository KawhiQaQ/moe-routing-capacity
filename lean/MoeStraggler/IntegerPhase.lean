module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- h experts, u upgraded slots, l=h-u. Every integral allocation has an l-set
    with at most m*l copies. The proof allows uneven and unused budgets. -/
theorem light_cut (v : Finset ι) (copies : ι → ℕ) (l u m : ℕ)
    (hv : v.card = l+u) (hb : ∑ i ∈ v, copies i ≤ m*v.card+u) :
    ∃ s ⊆ v, s.card = l ∧ ∑ i ∈ s, copies i ≤ m*l := by
  classical
  let lo := v.filter (fun i => copies i ≤ m)
  have hlo : lo ⊆ v := filter_subset _ _
  by_cases enough : l ≤ lo.card
  · obtain ⟨s, hs, hn⟩ := exists_subset_card_eq enough
    refine ⟨s, hs.trans hlo, hn, ?_⟩
    calc _ ≤ ∑ _i ∈ s, m := sum_le_sum (fun i hi => (mem_filter.mp (hs hi)).2)
         _ = _ := by simp [hn, Nat.mul_comm]
  · have hcount : u ≤ (v \ lo).card := by rw [card_sdiff_of_subset hlo]; omega
    obtain ⟨t, ht, hn⟩ := exists_subset_card_eq hcount
    have htv : t ⊆ v := ht.trans sdiff_subset
    have hbig : u * (m+1) ≤ ∑ i ∈ t, copies i := by
      calc _ = ∑ _i ∈ t, (m+1) := by simp [hn]
           _ ≤ _ := sum_le_sum (fun i hi => by
             have hh := mem_sdiff.mp (ht hi)
             have : ¬ copies i ≤ m := fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
             omega)
    refine ⟨v \ t, sdiff_subset, by rw [card_sdiff_of_subset htv, hn, hv]; omega, ?_⟩
    have h := sum_sdiff htv (f := copies)
    rw [hv, Nat.mul_add] at hb
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm u m] at hbig
    omega

def quadDemand (a b x : ℝ) := a*x+b*x^2

/-- A convex quadratic cut over a two-level integer capacity is controlled by two endpoints. -/
private theorem two_ranges {a b c m l h k : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hkh : k ≤ h) (h₁ : a+b*l ≤ c*m)
    (h₂ : quadDemand a b h ≤ c*(m*h+h-l)) :
    quadDemand a b k ≤ c*(m*k+max 0 (k-l)) := by
  by_cases hkl : k ≤ l
  · rw [max_eq_left (by linarith)]
    unfold quadDemand; nlinarith [mul_le_mul_of_nonneg_right h₁ hk,
      mul_nonneg (mul_nonneg hb hk) (sub_nonneg.mpr hkl)]
  · rw [max_eq_right (by linarith)]
    let g := fun z : ℝ => c*(m*z+z-l)-quadDemand a b z
    have gl : 0 ≤ g l := by dsimp [g,quadDemand]; nlinarith [mul_le_mul_of_nonneg_right h₁ hl]
    have gh : 0 ≤ g h := sub_nonneg.mpr h₂
    have ident : (h-l)*g k = (h-k)*g l + (k-l)*g h + b*(h-l)*(k-l)*(h-k) := by dsimp [g,quadDemand]; ring
    have pos : 0 ≤ (h-l)*g k := by
      rw [ident]
      exact add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hkh) gl) (mul_nonneg (by linarith) gh))
        (mul_nonneg (mul_nonneg (mul_nonneg hb (by linarith)) (by linarith)) (by linarith))
    have : 0 ≤ g k := nonneg_of_mul_nonneg_right pos (by linarith)
    dsimp [g] at this; linarith

def DiscreteFeasible (v : Finset ι) (budget : ℕ) (a b c : ℝ) : Prop :=
  ∃ n : ι → ℕ, (∀ i ∈ v, 1 ≤ n i) ∧ (∑ i ∈ v, n i) ≤ budget ∧
    ∀ s ⊆ v, quadDemand a b s.card ≤ c * ∑ i ∈ s, (n i : ℝ)

theorem integer_capacity_iff (v : Finset ι) (l u m : ℕ) (hv : v.card = l+u)
    (hl : 0 < l) (hm : 1 ≤ m) {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    DiscreteFeasible v (m*v.card+u) a b c ↔
    a + b*l ≤ c*m ∧ quadDemand a b v.card ≤ c*(m*v.card+u) := by
  classical
  constructor
  · rintro ⟨n, _, budget, cuts⟩
    obtain ⟨s, hs, he, hsum⟩ := light_cut v n l u m hv budget
    have hL := cuts s hs
    rw [he] at hL
    have hreal : (∑ i ∈ s, (n i : ℝ)) ≤ (m:ℝ)*l := by exact_mod_cast hsum
    have hfull : (∑ i ∈ v, (n i : ℝ)) ≤ (m:ℝ)*v.card+u := by exact_mod_cast budget
    refine ⟨?_, (cuts v (Subset.rfl)).trans (mul_le_mul_of_nonneg_left hfull hc)⟩
    have h := hL.trans (mul_le_mul_of_nonneg_left hreal hc)
    unfold quadDemand at h; apply (mul_le_mul_iff_of_pos_right (show 0 < (l:ℝ) by exact_mod_cast hl)).mp
    nlinarith
  · rintro ⟨h₁,h₂⟩
    obtain ⟨t, ht, hn⟩ := exists_subset_card_eq (s := v) (show u ≤ v.card by omega)
    let n := fun i => m + (if i ∈ t then 1 else 0)
    have hsum (s : Finset ι) : (∑ i ∈ s, n i) = m*s.card+(s ∩ t).card := by
      simp [n, sum_add_distrib, Nat.mul_comm]
    refine ⟨n, fun i _ => by dsimp [n]; omega, ?_, ?_⟩
    · rw [hsum, inter_eq_right.mpr ht, hn]
    intro s hs
    have hsub : s ∪ t ⊆ v := union_subset hs ht
    have hk := card_le_card hs
    have hu := card_le_card hsub
    have hi := card_union_add_card_inter s t
    have overlap : max 0 ((s.card:ℝ)-l) ≤ (s ∩ t).card := by
      apply max_le (by positivity)
      have : s.card ≤ (s ∩ t).card+l := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
    have hrel : (v.card:ℝ) = l+u := by exact_mod_cast hv
    have h₂' : quadDemand a b v.card ≤ c*((m:ℝ)*v.card+v.card-l) := by
      rwa [show (m:ℝ)*v.card+v.card-l = m*v.card+u by linarith]
    have h := two_ranges hb (by positivity : 0 ≤ (s.card:ℝ)) (by positivity) (by exact_mod_cast hk)
      h₁ h₂'
    have hsreal : (∑ i ∈ s, (n i:ℝ)) = (m:ℝ)*s.card+(s ∩ t).card := by exact_mod_cast hsum s
    rw [hsreal]; exact h.trans (mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)*s.card+max 0 ((s.card:ℝ)-l) ≤ m*s.card+(s ∩ t).card) hc)

/-- x is the upgraded share u/h. At the aggregate fractional threshold the
    light-cut constraint is equivalent to a lower bound on backup availability. -/
theorem backup_threshold {m x η : ℝ} (hm : 0 < m) (hx : 0 < x) :
    (1-η*x)/m ≤ 1/(m+x) ↔ 1/(m+x) ≤ η := by
  rw [div_le_div_iff₀ hm (by linarith), div_le_iff₀ (by linarith)]
  constructor
  · intro h; apply (mul_le_mul_iff_of_pos_right hx).mp; nlinarith
  · intro h; nlinarith [mul_le_mul_of_nonneg_right h hx.le]

/-- End-to-end critical line with indivisible copies. Demand and service are both
    expressed in units of 1/h² of total token mass. -/
theorem integer_backup_transition (v : Finset ι) (l u m : ℕ) (hv : v.card = l+u)
    (hl : 0 < l) (hu : 0 < u) (hm : 1 ≤ m) {η : ℝ} (hη : 0 ≤ η) :
    DiscreteFeasible v (m*v.card+u) ((1-η)*v.card) η
      ((v.card:ℝ)^2/(m*v.card+u)) ↔ (v.card:ℝ)/(m*v.card+u) ≤ η := by
  have hh : 0 < (v.card:ℝ) := by exact_mod_cast (show 0 < v.card by omega)
  have hden : 0 < (m:ℝ)*v.card+u := by positivity
  have hl' : (l:ℝ) = v.card-u := by
    have hh' : (v.card:ℝ) = l+u := by exact_mod_cast hv
    linarith
  rw [integer_capacity_iff v l u m hv hl hm hη (by positivity)]
  have full : quadDemand ((1-η)*v.card) η v.card ≤
        (v.card:ℝ)^2 / (m*v.card+u)*(m*v.card+u) := by
    rw [div_mul_cancel₀ _ hden.ne']; unfold quadDemand; nlinarith
  rw [and_iff_left full, hl', div_le_iff₀ hden]
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  constructor
  · intro h; apply (mul_le_mul_iff_of_pos_right hu').mp; nlinarith
  · intro h; nlinarith [mul_le_mul_of_nonneg_right h hu'.le]

omit [DecidableEq ι] in
/-- Counting uniform singletons and ordered independent pairs gives precisely
    the quadratic demand used above, in units of 1/h² of total mass. -/
theorem backup_trapped_mass (v s : Finset ι) (hv : 0 < v.card) (η : ℝ) :
    (v.card:ℝ)^2 * ((1-η)*(s.card/v.card:ℝ)+η*((s ×ˢ s).card/(v ×ˢ v).card:ℝ)) =
      quadDemand ((1-η)*v.card) η s.card := by
  have h : (v.card:ℝ) ≠ 0 := by positivity
  simp only [card_product,Nat.cast_mul,quadDemand]
  field_simp

end MoeStraggler
