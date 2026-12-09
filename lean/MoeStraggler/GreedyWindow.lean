module
public import MoeStraggler.ChoiceFluid
public import MoeStraggler.SampledGate
public import MoeStraggler.GaussianHall

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory
variable {n d : ℕ}

private theorem tilt_power (a μ : ℝ) (B : ℕ) (ha : 0≤1+μ) :
    Real.exp a * (1+μ)^B ≤ Real.exp (a+(B:ℝ)*μ) := by
  rw [Real.exp_add,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp μ]) _

/-- Quantitative two-sided concentration for a batch of the online router.
    The probabilities use iid candidate tuples and the actual sequential decisions. -/
theorem iid_greedy_hall_window (hn : 0<n) (hd : 0<d) (p : Fin n → ℝ) (hp : ∀ i, 0≤p i)
    (h1 : ∑ i,p i=1) (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n)
    (legal : ∀ x o, g x o∈choiceSet o) (best : ∀ (x : Fin n → ℝ) o i, i∈choiceSet o → x (g x o)≤x i)
    (B : ℕ) :
    let c := hallCF (d:ℝ) p/n
    rollout (choiceWeight p) g 0 (fun y => if ∃ i, 2*B*c≤y i then 1 else 0) B 0 ≤
      n*Real.exp (-(B:ℝ)*c/8) ∧
    rollout (choiceWeight p) g 0 (fun y => if ∀ i, y i≤B*c/2 then 1 else 0) B 0 ≤ Real.exp (-(B:ℝ)*c/8) := by
  classical
  let c := (hallRoot (d:ℝ) p)^(d:ℝ)
  have eqn : hallCF (d:ℝ) p/n=c := by unfold hallCF c; field_simp
  dsimp only; rw [eqn]
  obtain ⟨cuts,S,hs,tight⟩ := cut_optimizer hn hd p hp h1
  have pS := mass_nonneg hp S
  have cs : c*S.card≤1 := by
    rw [←tight]; apply pow_le_one₀ pS
    rw [←h1]; exact sum_le_univ_sum_of_nonneg hp
  have c0 : 0≤c := nonneg_of_mul_nonneg_left ((pow_nonneg pS d).trans_eq tight) (Nat.cast_pos.mpr hs.card_pos)
  let w := @choiceWeight n d p
  have w0 (o) : 0≤w o := prod_nonneg fun _ _ => hp _
  have w1 : ∑ o,w o=1 := by simpa [w,mass,h1] using iid_cut_identity (d:=d) p univ
  let a := Real.log 2
  have a0 : 0≤a := Real.log_nonneg (by norm_num)
  have ea : Real.exp a=2 := Real.exp_log (by norm_num)
  have hk : (1:ℝ)≤S.card := by exact_mod_cast hs.card_pos
  constructor
  · let t := 2*B*c
    have H := hall_chernoff w w0 w1 choiceSet g c0 a0 legal best
      (fun T => (iid_cut_identity p T).le.trans (cuts T)) B 0 t
    have H' := mul_le_mul_of_nonneg_left H (Real.exp_pos (-(a*t))).le
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at H'
    simp only [expSum,Pi.zero_apply,mul_zero,Real.exp_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,ea] at H'
    refine le_trans (le_of_eq ?_) (H'.trans ?_)
    · congr 1; funext y; dsimp only [t]; split_ifs <;> rfl
    rw [show (2:ℝ)-1=1 by norm_num,mul_one,←mul_assoc,mul_comm (n:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (tilt_power _ c B (by linarith)).trans
    apply Real.exp_le_exp.mpr
    have rate : 0≤2*a-1-1/8 := by dsimp [a]; linarith [Real.log_two_gt_d9]
    dsimp [t]; nlinarith [mul_nonneg rate (mul_nonneg (Nat.cast_nonneg B) c0)]
  · let t := (S.card:ℝ)*(B*c/2)
    have H := forced_chernoff w w0 w1 choiceSet g legal S a0 B 0 t
    rw [iid_cut_identity,tight,Real.exp_neg,ea] at H
    simp only [Pi.zero_apply,sum_const_zero,mul_zero,Real.exp_zero,mul_one] at H
    have H' := mul_le_mul_of_nonneg_left H (Real.exp_pos (a*t)).le
    rw [←mul_assoc,←Real.exp_add,show a*t+ -a*t=0 by ring,Real.exp_zero,one_mul] at H'
    have cmp := rollout_le w w0 g (fun y => if ∀ i, y i≤B*c/2 then 1 else 0)
      (fun y => if ∑ i∈S,y i≤t then 1 else 0) (by
        intro y; split_ifs with h hsum hsum
        · rfl
        · exfalso; apply hsum
          calc _ ≤ ∑ _i∈S,B*c/2 := sum_le_sum fun i _ => h i
               _ = _ := by simp [t]
        · norm_num
        · rfl) B 0
    apply (cmp.trans H').trans
    change _ ≤ Real.exp (-(B:ℝ)*c/8)
    have base : 0≤1+((2:ℝ)⁻¹-1)*(c*S.card) := by linarith
    apply (tilt_power _ _ B base).trans
    apply Real.exp_le_exp.mpr
    have rate : 0≤3/4-a := by dsimp [a]; linarith [Real.log_two_lt_d9]
    have bc := mul_nonneg (Nat.cast_nonneg B) c0
    dsimp [t]; nlinarith [mul_nonneg rate (mul_nonneg bc (Nat.cast_nonneg S.card)),mul_nonneg bc (sub_nonneg.mpr hk)]
end MoeStraggler
