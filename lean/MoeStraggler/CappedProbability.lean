module
public import MoeStraggler.CappedRouting

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology
variable {n d : ℕ}

theorem capped_compare (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o) (g C)
    (f h : ℕ → ℝ) (m : ℕ) (x : Fin n → ℕ) (k : ℕ)
    (dom : ∀ j,k ≤ j → j ≤ k+m → f j ≤ h j) :
    cappedEval w g C f m x k ≤ cappedEval w g C h m x k := by
  induction m generalizing x k with
  | zero => exact dom k le_rfl (by omega)
  | succ m ih =>
    apply sum_le_sum; intro o _; apply mul_le_mul_of_nonneg_left _ (wp o)
    split_ifs <;> apply ih <;> intro j h1 h2 <;> apply dom <;> omega

private theorem capped_affine (w : (Fin d → Fin n) → ℝ) (w1 : ∑ o,w o=1) (g C) (a b : ℝ)
    (m : ℕ) (x : Fin n → ℕ) (k : ℕ) :
    cappedEval w g C (fun j => a+b*j) m x k=a+b*cappedEval w g C Nat.cast m x k := by
  induction m generalizing x k with
  | zero => rfl
  | succ m ih =>
    simp only [cappedEval,ih]
    have eqn (o) : w o*(if x (g x o)<C then a+b*cappedEval w g C Nat.cast m (natBump x (g x o)) k else a+b*cappedEval w g C Nat.cast m x (k+1)) =
        w o*a+b*(w o*(if x (g x o)<C then cappedEval w g C Nat.cast m (natBump x (g x o)) k else cappedEval w g C Nat.cast m x (k+1))) := by split <;> ring
    simp_rw [eqn]; rw [sum_add_distrib,←mul_sum,←sum_mul,w1,one_mul]

/-- Markov bounds for both ends of the realized drop fraction, including the
    collapse regime where the *served* fraction supplies the small expectation. -/
theorem capped_markov (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o) (w1 : ∑ o,w o=1)
    (g C B) (hB : 0 < B) {ε : ℝ} (ep : 0 < ε) :
    let D := cappedEval w g C Nat.cast B 0 0/B
    let hi := cappedEval w g C (fun j => if ε ≤ (j:ℝ)/B then 1 else 0) B 0 0
    let lo := cappedEval w g C (fun j => if (j:ℝ)/B ≤ 1-ε then 1 else 0) B 0 0
    (0 ≤ hi ∧ hi ≤ D/ε) ∧ (0 ≤ lo ∧ lo ≤ (1-D)/ε) := by
  let M : ℝ := B
  have mp : 0 < M := Nat.cast_pos.mpr hB
  let f := fun j : ℕ => if ε ≤ (j:ℝ)/M then (1:ℝ) else 0
  let h := fun j : ℕ => if (j:ℝ)/M ≤ 1-ε then (1:ℝ) else 0
  have nonneg (F : ℕ → ℝ) (F0 : ∀ j,0 ≤ F j) : 0 ≤ cappedEval w g C F B 0 0 := by
    rw [←capped_const w w1 g C 0 B 0 0]; exact capped_compare w wp g C _ F _ _ _ (fun _ _ _ => F0 _)
  have h1 := capped_compare w wp g C f (fun j => 0+(1/(M*ε))*j) B 0 0 (fun j _ _ => by
    let z : ℝ := j
    have zp : 0 ≤ z := Nat.cast_nonneg _
    dsimp only [f]; split_ifs with ok
    · have jj := (le_div_iff₀ mp).mp ok
      rw [zero_add,one_div_mul_eq_div,le_div_iff₀ (mul_pos mp ep)]; linarith
    · positivity)
  have h2 := capped_compare w wp g C h (fun j => 1/ε+(-(1/(M*ε)))*j) B 0 0 (fun j _ jB => by
    have bound : (j:ℝ) ≤ M := Nat.cast_le.mpr (by simpa using jB)
    have id : 1/ε+(-(1/(M*ε)))*(j:ℝ)=(M-j)/(M*ε) := by field_simp; ring
    rw [id]; dsimp only [h]; split_ifs with ok
    · rw [le_div_iff₀ (mul_pos mp ep)]; nlinarith [(div_le_iff₀ mp).mp ok]
    · exact div_nonneg (sub_nonneg.mpr bound) (mul_pos mp ep).le)
  rw [capped_affine w w1] at h1 h2
  refine ⟨⟨nonneg f (fun _ => by dsimp [f]; split <;> norm_num),h1.trans_eq ?_⟩,
    ⟨nonneg h (fun _ => by dsimp [h]; split <;> norm_num),h2.trans_eq ?_⟩⟩
  all_goals change _ = _; dsimp only [M]; ring

noncomputable def onNatLoads (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n) :=
  fun (x : Fin n → ℕ) => g (fun i => (x i:ℝ))

private theorem cast_bump (x : Fin n → ℕ) (j : Fin n) :
    (fun i => (natBump x j i:ℝ))=nextLoad (fun i => (x i:ℝ)) j 0 := by
  funext i; by_cases h : i=j <;> simp [natBump,nextLoad,h]

private theorem no_success (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o) (w1 : ∑ o,w o=1)
    (g C m x k) (kp : 0 < k) :
    cappedEval w g C (fun j => if j=0 then 1 else 0) m x k=0 := by
  apply le_antisymm
  · apply le_trans _ (capped_const w w1 g C 0 m x k).le
    apply capped_compare w wp; intro j lo _; simp [show j≠0 by omega]
  · apply (capped_const w w1 g C 0 m x k).ge.trans
    apply capped_compare w wp; intro j _ _; split <;> norm_num

private theorem above_stays_above (w : (Fin d → Fin n) → ℝ) (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n)
    (C : ℕ) (m : ℕ) (x : Fin n → ℝ) (bad : ∃ i,(C:ℝ)<x i) :
    rollout w g 0 (fun y => if ∀ i,y i ≤ C then 1 else 0) m x=0 := by
  obtain ⟨i,big⟩ := bad
  induction m generalizing x with
  | zero => simp [rollout,show ¬∀ j,x j ≤ C from fun h => big.not_ge (h i)]
  | succ m ih =>
    apply sum_eq_zero; intro o _; rw [ih]; simp
    unfold nextLoad; split <;> linarith

/-- Coupled on the identical token stream, the first drop is exactly the first
    uncapped integer load to exceed the capacity. The equality holds for arbitrary
    deterministic routing choices, even when tie breaking uses the entire state. -/
theorem capped_no_drop (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o) (w1 : ∑ o,w o=1)
    (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n) (C m : ℕ) (x : Fin n → ℕ) (ok : ∀ i,x i ≤ C) :
    cappedEval w (onNatLoads g) C (fun j => if j=0 then 1 else 0) m x 0 =
      rollout w g 0 (fun y => if ∀ i,y i ≤ C then 1 else 0) m (fun i => (x i:ℝ)) := by
  induction m generalizing x with
  | zero => simp [cappedEval,rollout,ok]
  | succ m ih =>
    apply sum_congr rfl; intro o _; congr 1
    let j := onNatLoads g x o
    change (if x j<C then _ else _)=rollout w g 0 _ m (nextLoad _ j 0)
    split_ifs with accept
    · rw [ih,cast_bump]
      intro i; change natBump x j i ≤ C; by_cases h : i=j
      · subst i; simp [natBump]; omega
      · simpa [natBump,h] using ok i
    · rw [no_success w wp w1 _ _ _ _ _ (by decide : 0 < 0+1),above_stays_above]
      exact ⟨j,by simp [nextLoad]; exact_mod_cast (show C < x j+1 by omega)⟩

theorem capped_any_drop (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o) (w1 : ∑ o,w o=1)
    (g C m) : cappedEval w g C (fun j => if 0<j then 1 else 0) m 0 0 =
      1-cappedEval w g C (fun j => if j=0 then 1 else 0) m 0 0 := by
  have cmp (x : Fin n → ℕ) (k) : cappedEval w g C (fun j => if 0<j then 1 else 0) m x k+
      cappedEval w g C (fun j => if j=0 then 1 else 0) m x k=1 := by
    induction m generalizing x k with
    | zero => by_cases h : k=0 <;> simp [cappedEval,h,Nat.pos_of_ne_zero]
    | succ m ih =>
      simp only [cappedEval,←sum_add_distrib]; conv_rhs => rw [←w1]
      apply sum_congr rfl; intro o _; rw [←mul_add]; split_ifs <;> rw [ih,mul_one]
  linarith [cmp 0 0]
/-- Probabilities of complementary integer peak events for the uncapped router. -/
theorem rollout_peak_compl (w : (Fin d → Fin n) → ℝ) (w1 : ∑ o,w o=1)
    (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n) (C : ℝ) (m : ℕ) (x : Fin n → ℝ) :
    rollout w g 0 (fun y => if ∀ i,y i ≤ C then 1 else 0) m x+
      rollout w g 0 (fun y => if ∃ i,C<y i then 1 else 0) m x=1 := by
  induction m generalizing x with
  | zero =>
    by_cases h : ∀ i,x i ≤ C
    · have hn : ¬∃ i,C<x i := fun ⟨i,hi⟩ => hi.not_ge (h i); simp [rollout,h,hn]
    · push_neg at h; obtain ⟨i,hi⟩ := h
      simp [rollout,show ¬∀ j,x j ≤ C from fun H => hi.not_ge (H i),show ∃ j,C<x j from ⟨i,hi⟩]
  | succ m ih =>
    simp only [rollout,←sum_add_distrib]; conv_rhs => rw [←w1]
    apply sum_congr rfl; intro o _; rw [←mul_add,ih,mul_one]
end MoeStraggler
