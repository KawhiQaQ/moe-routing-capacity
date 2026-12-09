module
public import Mathlib

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gainSum (g : ι → ℕ → ℝ) (i : ι) (n : ℕ) := ∑ k ∈ range n, g i k

/-- A run is specified by its choices, including arbitrary tie breaking. -/
inductive MarginalRun (g : ι → ℕ → ℝ) : ℕ → (ι → ℕ) → Prop
  | start : MarginalRun g 0 (fun _ => 0)
  | step {n x} (run : MarginalRun g n x) (j : ι) (best : ∀ i, g i (x i) ≤ g j (x j)) :
      MarginalRun g (n+1) (Function.update x j (x j+1))

theorem marginal_run_exists [Nonempty ι] (g : ι → ℕ → ℝ) (R : ℕ) :
    ∃ x, MarginalRun g R x := by
  induction R with
  | zero => exact ⟨_,MarginalRun.start⟩
  | succ R ih =>
    obtain ⟨x,run⟩ := ih
    obtain ⟨j,_,best⟩ := exists_max_image univ (fun i => g i (x i)) univ_nonempty
    exact ⟨_,run.step j (fun i => best i (mem_univ i))⟩

omit [Fintype ι] in
theorem marginal_certificate {g : ι → ℕ → ℝ} (mono : ∀ i, Antitone (g i))
    {n : ℕ} {x : ι → ℕ} (run : MarginalRun g n x) (hn : 0 < n) :
    ∃ price : ℝ, (∀ i k, k < x i → price ≤ g i k) ∧ ∀ i, g i (x i) ≤ price := by
  induction run with
  | start => omega
  | @step n x run j best ih =>
    refine ⟨g j (x j), ?_, ?_⟩
    · intro i k hk
      by_cases h : i=j
      · subst i; rw [Function.update_self] at hk; exact mono j (Nat.le_of_lt_succ hk)
      · rw [Function.update_of_ne h] at hk
        cases n with
        | zero => cases run; simp at hk
        | succ n =>
          obtain ⟨price,p,q⟩ := ih (by omega)
          exact (q j).trans (p i k hk)
    · intro i; by_cases h : i=j
      · subst i; rw [Function.update_self]; exact mono j (Nat.le_succ _)
      · rw [Function.update_of_ne h]; exact best i

theorem marginal_budget {g : ι → ℕ → ℝ} {n : ℕ} {x : ι → ℕ} (run : MarginalRun g n x) :
    ∑ i, x i = n := by
  induction run with
  | start => simp
  | @step n x run j best ih =>
    rw [← sum_erase_add _ _ (mem_univ j),Function.update_self,← ih,
      ← sum_erase_add _ _ (mem_univ j)]
    have h : ∀ i ∈ univ.erase j, Function.update x j (x j+1) i = x i :=
      fun _ hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [sum_congr rfl h]; simp [Nat.add_assoc]

private theorem price_bound {g : ℕ → ℝ} {k : ℕ} {v : ℝ} (hbuy : ∀ j < k, v ≤ g j)
    (hwait : ∀ j, k ≤ j → g j ≤ v) (n : ℕ) :
    (∑ j ∈ range n, g j) - n*v ≤ (∑ j ∈ range k, g j) - k*v := by
  by_cases hk : n ≤ k
  · have h := sum_le_sum (s:=Ico n k) (fun j hj => hbuy j (mem_Ico.mp hj).2)
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hk] at h
    have eqn := sum_range_add_sum_Ico g hk
    linarith
  · have hkn := le_of_not_ge hk
    have h := sum_le_sum (s:=Ico k n) (fun j hj => hwait j (mem_Ico.mp hj).1)
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hkn] at h
    have eqn := sum_range_add_sum_Ico g hkn
    linarith

theorem integer_greedy_optimal {g : ι → ℕ → ℝ} (mono : ∀ i, Antitone (g i))
    {n : ℕ} {x : ι → ℕ} (run : MarginalRun g n x) (y : ι → ℕ) (hy : ∑ i, y i = n) :
    (∑ i, gainSum g i (y i)) ≤ ∑ i, gainSum g i (x i) := by
  have hx := marginal_budget run
  by_cases hn : n=0
  · have hzero (v : ι → ℕ) (h : ∑ i, v i = 0) (i : ι) : v i = 0 := by
      have := single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ i); omega
    simp [hzero x (hx.trans hn),hzero y (hy.trans hn)]
  obtain ⟨v,hbuy,hwait⟩ := marginal_certificate mono run (Nat.pos_of_ne_zero hn)
  have h := sum_le_sum (s:=univ) (fun i _ => price_bound (hbuy i)
    (fun j hj => (mono i hj).trans (hwait i)) (y i))
  simp only [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hx, hy] at h
  unfold gainSum; linarith

end MoeStraggler
