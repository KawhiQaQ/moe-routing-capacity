module
public import MoeStraggler.PrefixCuts

@[expose] public section
namespace MoeStraggler
open Finset

/-- Prefix running maximum including the empty prefix. -/
noncomputable def runningBudget (p : ℕ → ℝ) (d : ℕ) (A : ℝ) (k : ℕ) :=
  (range (k+1)).sup' (by simp) (fun j => A*(∑ i∈range j,p i)^d-j)

noncomputable def runningCopy (p : ℕ → ℝ) (d : ℕ) (A : ℝ) (i : ℕ) :=
  runningBudget p d A (i+1)-runningBudget p d A i

private theorem prefix_envelope (p : ℕ → ℝ) (hp : ∀ i,0≤p i) (sorted : Antitone p)
    (d : ℕ) (A : ℝ) (hA : 0≤A) (k : ℕ) :
    envelope (fun S => A*(∑ i∈S,p i)^d-S.card) (range k)=runningBudget p d A k := by
  classical
  apply le_antisymm
  · apply sup'_le; intro S hs
    have sub := mem_powerset.mp hs
    have card : S.card≤k := by simpa using card_le_card sub
    have bound := le_sup' (fun j : ℕ => A*(∑ i∈range j,p i)^d-j) (mem_range.mpr (Nat.lt_succ_of_le card))
    apply le_trans _ bound; exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg (fun i _ => hp i)) (sorted_prefix p sorted S) d) hA) _
  · apply sup'_le; intro j hj
    have h := le_envelope (fun S => A*(∑ i∈S,p i)^d-S.card) (range_mono (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    simpa only [card_range] using h

/-- Explicit increments of the running prefix maximum cover every cut. Their
    sum is the minimum continuous extra budget at a prescribed throughput. -/
theorem running_copy_optimal (p : ℕ → ℝ) (hp : ∀ i,0≤p i) (sorted : Antitone p)
    (d : ℕ) (hd : d≠0) (A : ℝ) (hA : 0≤A) (E : ℕ) :
    (∀ i,0≤runningCopy p d A i) ∧
    (∑ i∈range E,runningCopy p d A i)=runningBudget p d A E ∧
    (∀ S⊆range E, A*(∑ i∈S,p i)^d-S.card ≤ ∑ i∈S,runningCopy p d A i) ∧
    ∀ r : ℕ → ℝ, (∀ i,0≤r i) → (∀ S⊆range E, A*(∑ i∈S,p i)^d-S.card ≤ ∑ i∈S,r i) →
      runningBudget p d A E ≤ ∑ i∈range E,r i := by
  classical
  let H := runningBudget p d A
  let r := runningCopy p d A
  let f := fun (S : Finset ℕ) => A*(∑ i∈S,p i)^d-S.card
  have e := prefix_envelope p hp sorted d A hA
  have zero : H 0=0 := by simp [H,runningBudget,hd]
  have non (i : ℕ) : 0≤r i := by
    apply sub_nonneg.mpr; apply sup'_le; intro j hj
    exact le_sup' (fun j : ℕ => A*(∑ i∈range j,p i)^d-j) (range_mono (Nat.le_succ _) hj)
  have hm : Supermod f := by
    intro S T
    have a := mul_le_mul_of_nonneg_left (mass_power_supermod p hp d S T) hA
    have b : ((S∪T).card:ℝ)+(S∩T).card=S.card+T.card := by exact_mod_cast card_union_add_card_inter S T
    dsimp only [f]; linarith
  have fits (k : ℕ) : ∀ S⊆range k, f S≤∑ i∈S,r i := by
    induction k with
    | zero =>
      intro S hs
      have emp : S=∅ := by simpa using hs
      simp [emp,f,hd]
    | succ k ih =>
      have step := (cover_extension hm (range k) k (notMem_range_self) r non ih).2
      have v : envelope f (insert k (range k))-envelope f (range k)=r k := by rw [←range_add_one]; exact congrArg₂ (·-·) (e _) (e _)
      rw [v,Function.update_eq_self,←range_add_one] at step; exact step
  refine ⟨non,?_,fits E,?_⟩
  · change (∑ i∈range E,(H (i+1)-H i))=H E
    induction E with
    | zero => simpa using zero.symm
    | succ k ih => rw [sum_range_succ,ih]; ring
  · intro x nx fit
    obtain ⟨S,hs,eqn⟩ := envelope_attained f (range E)
    rw [←e,←eqn]
    exact (fit S hs).trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => nx i))

noncomputable def prefixCriticalCF (p : ℕ → ℝ) (d E : ℕ) (R : ℝ) :=
  (range (E+1)).sup' (by simp) (fun k => E*(∑ i∈range k,p i)^d/(k+R))

/-- The minimum is attained at the displayed capacity. k=0 contributes zero.
    The feasible allocation is measured in divisible, unit-cost additional copies. -/
theorem prefix_critical_attained (p : ℕ → ℝ) (hp : ∀ i,0≤p i) (sorted : Antitone p)
    (d E : ℕ) (hd : d≠0) (hn : 0<E) (norm : ∑ i∈range E,p i=1) {R : ℝ} (hR : 0≤R) :
    let C := prefixCriticalCF p d E R
    0<C ∧ (∀ γ : ℝ, 0<γ →
      ((∃ r : ℕ → ℝ, (∀ i,0≤r i) ∧ (∑ i∈range E,r i)≤R ∧
        ∀ S⊆range E,E*(∑ i∈S,p i)^d≤γ*(S.card+∑ i∈S,r i)) ↔ C≤γ)) := by
  let C := prefixCriticalCF p d E R
  let z := fun k : ℕ => E*(∑ i∈range k,p i)^d/(k+R)
  have lb (k : ℕ) (hk : k≤E) : z k≤C := le_sup' z (mem_range.mpr (Nat.lt_succ_of_le hk))
  have pos : 0<C := by
    apply lt_of_lt_of_le _ (lb E le_rfl); dsimp [z]; rw [norm,one_pow,mul_one]
    exact div_pos (Nat.cast_pos.mpr hn) (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) hR)
  refine ⟨pos,?_⟩; intro γ G
  have row (a b : ℝ) : E*a≤γ*b ↔ ((E:ℝ)/γ)*a≤b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ G,mul_comm b]
  have transform (r : ℕ → ℝ) (S : Finset ℕ) :
      E*(∑ i∈S,p i)^d≤γ*(S.card+∑ i∈S,r i) ↔ ((E:ℝ)/γ)*(∑ i∈S,p i)^d-S.card≤∑ i∈S,r i := by
    rw [row]; constructor <;> intro h <;> linarith
  simp_rw [transform,prefix_budget_iff p hp sorted d E hd _ R (div_nonneg (Nat.cast_nonneg E) G.le)]
  constructor
  · intro h; apply sup'_le; intro k hk
    by_cases kz : k=0
    · simp [kz,hd,G.le]
    · apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero kz)) hR)).mpr
      exact (row _ _).mpr (h k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  · intro ok k hk
    by_cases kz : k=0
    · simp [kz,hd,hR]
    · have H := (div_le_iff₀ (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero kz)) hR)).mp ((lb k hk).trans ok)
      apply (row _ _).mp; linarith
end MoeStraggler
