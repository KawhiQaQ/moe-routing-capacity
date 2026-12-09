module
public import MoeStraggler.OnlineGaussian

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology
variable {n d : ℕ}

def natBump (x : Fin n → ℕ) (j : Fin n) (i : Fin n) := x i+if i=j then 1 else 0

/-- Expectation of a terminal function of the actual count of dropped tokens.
    Each fresh tuple is drawn independently. A full chosen lane drops that token. -/
def cappedEval (w : (Fin d → Fin n) → ℝ) (g : (Fin n → ℕ) → (Fin d → Fin n) → Fin n)
    (C : ℕ) (f : ℕ → ℝ) : ℕ → (Fin n → ℕ) → ℕ → ℝ
  | 0, _, k => f k
  | m+1, x, k => ∑ o, w o*(if x (g x o)<C then cappedEval w g C f m (natBump x (g x o)) k
      else cappedEval w g C f m x (k+1))

private theorem capped_bounds_step (x : Fin n → ℕ) (j : Fin n) {C : ℕ}
    (bounds : ∀ i,x i ≤ C) (ok : x j < C) (i) : natBump x j i ≤ C := by
  by_cases eqn : i=j
  · subst i; simp [natBump]; omega
  · simpa [natBump,eqn] using bounds i

theorem capped_const (w : (Fin d → Fin n) → ℝ) (total : ∑ o,w o=1) (g C) (r : ℝ)
    (m : ℕ) (x : Fin n → ℕ) (k : ℕ) : cappedEval w g C (fun _ => r) m x k=r := by
  induction m generalizing x k with
  | zero => rfl
  | succ m ih => simp only [cappedEval,ih,ite_self,←sum_mul,total,one_mul]

private theorem cap_expected_range (w : (Fin d → Fin n) → ℝ) (wp : ∀ o,0 ≤ w o)
    (total : ∑ o,w o=1) (g C m x k) : 0 ≤ cappedEval w g C Nat.cast m x k ∧
    cappedEval w g C Nat.cast m x k ≤ (k+m:ℕ) := by
  induction m generalizing x k with
  | zero => simp [cappedEval]
  | succ m ih =>
    constructor
    · apply sum_nonneg; intro o _; apply mul_nonneg (wp o); split <;> apply (ih ..).1
    · apply (sum_le_sum (g:=fun o => w o*((k+(m+1):ℕ):ℝ)) (fun o _ => mul_le_mul_of_nonneg_left ?_ (wp o))).trans_eq
      · rw [←sum_mul,total,one_mul]
      · split
        · exact (ih _ k).2.trans (by exact_mod_cast (show k+m ≤ k+(m+1) by omega))
        · simpa only [Nat.succ_add,Nat.add_succ] using (ih x (k+1)).2

private theorem forced_drop (p : Fin n → ℝ) (hp : ∀ i,0 ≤ p i) (total : ∑ i,p i=1)
    (g : (Fin n → ℕ) → (Fin d → Fin n) → Fin n) (legal : ∀ x o,g x o∈choiceSet o)
    (C m : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ) (k : ℕ) (bounds : ∀ i,x i ≤ C) :
    (k:ℝ)+(∑ i∈S,(x i:ℝ))+m*(mass p S)^d-C*S.card ≤ cappedEval (choiceWeight p) g C Nat.cast m x k := by
  let w := @choiceWeight n d p
  have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => hp _
  have w1 : ∑ o,w o=1 := by simpa [w,mass,total] using iid_cut_identity (d:=d) p univ
  induction m generalizing x k with
  | zero =>
    have hh := sum_le_sum (s:=S) (fun i _ => (Nat.cast_le.mpr (bounds i) : (x i:ℝ) ≤ C))
    simp only [sum_const,nsmul_eq_mul] at hh
    simp only [cappedEval,Nat.cast_zero,zero_mul,add_zero]; linarith
  | succ m ih =>
    let A := (k:ℝ)+(∑ i∈S,(x i:ℝ))+m*(mass p S)^d-C*S.card
    let forced := fun o : Fin d → Fin n => if choiceSet o⊆S then (1:ℝ) else 0
    have step (o) : A+forced o ≤ (if x (g x o)<C then cappedEval w g C Nat.cast m (natBump x (g x o)) k else cappedEval w g C Nat.cast m x (k+1)) := by
      split_ifs with ok
      · apply le_trans _ (ih _ _ (capped_bounds_step x _ bounds ok))
        have inc : (∑ i∈S,((natBump x (g x o) i:ℕ):ℝ))=(∑ i∈S,(x i:ℝ))+(if g x o∈S then 1 else 0) := by
          simp [natBump,Nat.cast_ite,sum_add_distrib]
        rw [inc]; dsimp only [A,forced]; split_ifs with h hh hh
        all_goals try linarith
        exact False.elim (hh (h (legal x o)))
      · apply le_trans _ (ih x (k+1) bounds); dsimp [A,forced]; split_ifs <;> push_cast <;> linarith
    have avg := sum_le_sum (s:=univ) (fun o _ => mul_le_mul_of_nonneg_left (step o) (wp o))
    have eqn (o) : w o*forced o=if choiceSet o⊆S then w o else 0 := by dsimp [forced]; split <;> simp
    simp_rw [mul_add,eqn] at avg
    rw [sum_add_distrib,←sum_mul,w1,one_mul,show (∑ o, if choiceSet o⊆S then w o else 0)=(mass p S)^d from iid_cut_identity p S] at avg
    change _ ≤ ∑ o,w o*_ ; dsimp only [A] at avg; push_cast; linarith

private theorem full_tuple_bound (hd : 0 < d) (p : Fin n → ℝ) (hp : ∀ i,0 ≤ p i) (total : ∑ i,p i=1)
    (g : (Fin n → ℕ) → (Fin d → Fin n) → Fin n) (best : ∀ (x : Fin n → ℕ) o i,i∈choiceSet o → x (g x o) ≤ x i)
    (B C : ℕ) (cp : 0 < C) (h : ℝ) (hn : 0 ≤ h) (x : Fin n → ℕ) (occ : ∑ i,x i ≤ B) :
    (∑ o, if x (g x o)<C then 0 else choiceWeight p o) ≤
      (∑ i,max 0 (p i-h))+(B:ℝ)*h/C := by
  let S := univ.filter fun i => C ≤ x i
  have incl (o : Fin d → Fin n) : (if x (g x o)<C then 0 else choiceWeight p o) ≤
      (if choiceSet o⊆S then choiceWeight p o else 0) := by
    have wp : 0 ≤ choiceWeight p o := prod_nonneg (fun _ _ => hp _)
    by_cases ok : x (g x o)<C
    · simp only [if_pos ok]; split <;> linarith
    · have hs : choiceSet o ⊆ S := fun i hi => mem_filter.mpr ⟨mem_univ _,(le_of_not_gt ok).trans (best x o i hi)⟩
      simp [ok,hs]
  have sumx : S.card*C ≤ B := by
    have H := sum_le_sum (s:=S) (f:=fun _ => C) (fun i hi => (mem_filter.mp hi).2)
    simp only [sum_const,nsmul_eq_mul] at H
    exact (H.trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))).trans occ
  have cs : (S.card:ℝ)*h ≤ (B:ℝ)*h/C := by
    have nC : (S.card:ℝ)*C ≤ B := by exact_mod_cast sumx
    apply (le_div_iff₀ (Nat.cast_pos.mpr cp)).mpr
    nlinarith [mul_le_mul_of_nonneg_right nC hn]
  have m1 : mass p S ≤ 1 := by rw [←total]; exact sum_le_univ_sum_of_nonneg hp
  have power : (mass p S)^d ≤ mass p S := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ]; exact mul_le_of_le_one_left (mass_nonneg hp _) (pow_le_one₀ (mass_nonneg hp _) m1)
  have bound := sum_le_sum (s:=S) (fun i _ => show p i ≤ max 0 (p i-h)+h by linarith [le_max_right 0 (p i-h)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at bound
  apply (sum_le_sum (fun o _ => incl o)).trans; rw [iid_cut_identity]
  exact power.trans (bound.trans (add_le_add (sum_le_univ_sum_of_nonneg (fun i => le_max_left 0 (p i-h))) cs))

private theorem cap_expected_upper (hd : 0 < d) (p : Fin n → ℝ) (hp : ∀ i,0 ≤ p i) (total : ∑ i,p i=1)
    (g : (Fin n → ℕ) → (Fin d → Fin n) → Fin n) (best : ∀ (x : Fin n → ℕ) o i,i∈choiceSet o → x (g x o) ≤ x i)
    (B C : ℕ) (cp : 0 < C) (h : ℝ) (hn : 0 ≤ h) (m : ℕ) (x : Fin n → ℕ) (k : ℕ) (left : (∑ i,x i)+m ≤ B) :
    cappedEval (choiceWeight p) g C Nat.cast m x k ≤ (k:ℝ)+m*((∑ i,max 0 (p i-h))+(B:ℝ)*h/C) := by
  let w := @choiceWeight n d p
  have wp (o) : 0 ≤ w o := prod_nonneg (fun _ _ => hp _)
  have w1 : ∑ o,w o=1 := by simpa [w,mass,total] using iid_cut_identity (d:=d) p univ
  let D := (∑ i,max 0 (p i-h))+(B:ℝ)*h/C
  induction m generalizing x k with
  | zero => simp [cappedEval]
  | succ m ih =>
    let A := (k:ℝ)+m*D
    have step (o) : w o*(if x (g x o)<C then cappedEval w g C Nat.cast m (natBump x (g x o)) k else cappedEval w g C Nat.cast m x (k+1)) ≤
        w o*A+(if x (g x o)<C then 0 else w o) := by
      split_ifs with ok
      · have c : (∑ i,natBump x (g x o) i)=(∑ i,x i)+1 := by simp [natBump,sum_add_distrib]
        have H := ih (natBump x (g x o)) k (by rw [c]; omega)
        exact (mul_le_mul_of_nonneg_left H (wp o)).trans_eq (by ring)
      · have H := ih x (k+1) (by omega)
        apply (mul_le_mul_of_nonneg_left H (wp o)).trans_eq; dsimp only [A,D]; push_cast; ring
    have H := sum_le_sum (s:=univ) (fun o _ => step o)
    rw [sum_add_distrib,←sum_mul,w1,one_mul] at H
    have J := full_tuple_bound hd p hp total g best B C cp h hn x (by omega)
    change _ ≤ D at J
    apply H.trans; dsimp only [A]; push_cast; linarith

/-- Finite-token conditional expected-loss bounds. The lower bound holds for
    every legal choice; the upper uses a currently shortest candidate. -/
theorem capped_drop_bounds (hd : 0 < d) (p : Fin n → ℝ) (hp : ∀ i,0 ≤ p i) (total : ∑ i,p i=1)
    (g : (Fin n → ℕ) → (Fin d → Fin n) → Fin n) (legal : ∀ x o,g x o∈choiceSet o)
    (best : ∀ (x : Fin n → ℕ) o i,i∈choiceSet o → x (g x o) ≤ x i) (B C : ℕ) (bp : 0 < B) {c h : ℝ}
    (hc : (C:ℝ) ≤ B*c) (hn : 0 ≤ h) :
    let D := cappedEval (choiceWeight p) g C Nat.cast B 0 0/(B:ℝ)
    0 ≤ D ∧ D ≤ 1 ∧ cutLoss p d c ≤ D ∧ (0<C → D ≤ (∑ i,max 0 (p i-h))+(B:ℝ)*h/C) := by
  let w := @choiceWeight n d p
  have wp (o) : 0 ≤ w o := prod_nonneg fun _ _ => hp _
  have w1 : ∑ o,w o=1 := by simpa [w,mass,total] using iid_cut_identity (d:=d) p univ
  have R := cap_expected_range w wp w1 g C B 0 0
  have b0 : 0 < (B:ℝ) := Nat.cast_pos.mpr bp
  refine ⟨div_nonneg R.1 b0.le,(div_le_one b0).mpr (by simpa using R.2),?_,?_⟩
  · apply sup'_le; intro S _
    apply (le_div_iff₀ b0).mpr
    have H := forced_drop p hp total g legal C B S 0 0 (fun _ => Nat.zero_le _)
    simp only [Pi.zero_apply,Nat.cast_zero,sum_const_zero,zero_add] at H
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg S.card)]
  · intro cp; apply (div_le_iff₀ b0).mpr
    have H := cap_expected_upper hd p hp total g best B C cp h hn B 0 0 (by simp)
    simpa only [Nat.cast_zero,zero_add,mul_comm (B:ℝ)] using H
end MoeStraggler
