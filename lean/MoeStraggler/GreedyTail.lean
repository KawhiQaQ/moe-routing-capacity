module
public import MoeStraggler.ProbabilisticBounds

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]
noncomputable def expSum (a : ℝ) (x : ι → ℝ) := ∑ i, Real.exp (a*x i)

private theorem exp_step (x : ι → ℝ) (a : ℝ) (j : ι) :
    expSum a (nextLoad x j 0) = expSum a x + (Real.exp a-1)*Real.exp (a*x j) := by
  have h (i : ι) : Real.exp (a*nextLoad x j 0 i) =
      Real.exp (a*x i) + if i=j then (Real.exp a-1)*Real.exp (a*x j) else 0 := by
    by_cases hi : i=j
    · subst i; simp [nextLoad,mul_add,Real.exp_add]; ring
    · simp [hi,nextLoad]
  simp [expSum,h,sum_add_distrib]

/-- Dimension-sensitive Chernoff bound, from the Hall cut conditions directly.
    Each symbol is independently sampled; the router can recompute the least-loaded
    eligible lane after each arrival. No limit in E or B is taken. -/
theorem hall_chernoff (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (edges : ω → Finset ι) (g : (ι → ℝ) → ω → ι) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hge : ∀ x o, g x o ∈ edges o) (hmin : ∀ (x : ι → ℝ) o i, i ∈ edges o → x (g x o) ≤ x i)
    (cuts : ∀ s : Finset ι, (∑ o, if edges o ⊆ s then w o else 0) ≤ c*s.card)
    (n : ℕ) (x : ι → ℝ) (t : ℝ) :
    Real.exp (a*t) * rollout w g 0 (fun y => if ∃ i, t ≤ y i then 1 else 0) n x ≤
      (1+c*(Real.exp a-1))^n * expSum a x := by
  classical
  let K := 1+c*(Real.exp a-1)
  have hA : 0 ≤ Real.exp a-1 := sub_nonneg.mpr ((Real.one_le_exp_iff).mpr ha)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change _ ≤ K^n * _
  induction n generalizing x with
  | zero =>
    simp only [rollout,pow_zero,one_mul]; split_ifs with hh
    · obtain ⟨i,hi⟩ := hh; rw [mul_one]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ha)).trans
        (single_le_sum (fun j _ => (Real.exp_pos (a*x j)).le) (mem_univ i))
    · rw [mul_zero]; apply sum_nonneg; intros; positivity
  | succ n ih =>
    have hs := score_of_cuts w edges (g x) (fun i => Real.exp (a*x i)) (fun _ => (Real.exp_pos _).le)
      (hge x) (fun o i hi => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmin x o i hi) ha)) cuts
    have drift : ∑ o, w o * expSum a (nextLoad x (g x o) 0) ≤ K*expSum a x := by
      simp_rw [exp_step, mul_add, mul_left_comm (w _) (Real.exp a-1)]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum,hw1,one_mul]
      change _ ≤ (1+c*(Real.exp a-1))*expSum a x
      change _ ≤ c*expSum a x at hs
      nlinarith [mul_le_mul_of_nonneg_left hs hA]
    have hh := sum_le_sum (s:= (univ : Finset ω)) (fun o _ => mul_le_mul_of_nonneg_left (ih (nextLoad x (g x o) 0)) (hw o))
    simp_rw [mul_left_comm (w _) (K^n)] at hh
    rw [←mul_sum] at hh
    simp only [rollout,mul_sum,pow_succ]
    simp_rw [mul_left_comm (Real.exp (a*t))]
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left drift (pow_nonneg hK n))

omit [Fintype ι] in
/-- A fixed forced cut gives the complementary lower tail for every legal online policy.
    x is the initial vector of token counts; take x=0 for an empty batch. -/
theorem forced_chernoff (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (edges : ω → Finset ι) (g : (ι → ℝ) → ω → ι) (hge : ∀ x o, g x o ∈ edges o)
    (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x : ι → ℝ) (t : ℝ) :
    Real.exp (-a*t) * rollout w g 0 (fun y => if (∑ i ∈ s, y i) ≤ t then 1 else 0) n x ≤
      (1+(Real.exp (-a)-1)*(∑ o, if edges o ⊆ s then w o else 0))^n *
        Real.exp (-a*∑ i ∈ s, x i) := by
  classical
  let fac := fun o => if edges o ⊆ s then Real.exp (-a) else 1
  let K := ∑ o, w o * fac o
  let V := fun y : ι → ℝ => Real.exp (-a*∑ i ∈ s, y i)
  have hK : 0 ≤ K := sum_nonneg (fun o _ => mul_nonneg (hw o) (by dsimp [fac]; split_ifs <;> positivity))
  have hKeq : K = 1+(Real.exp (-a)-1)*(∑ o, if edges o ⊆ s then w o else 0) := by
    have eqn (o : ω) : w o*fac o = w o+(Real.exp (-a)-1)*(if edges o ⊆ s then w o else 0) := by
      dsimp [fac]; split_ifs <;> ring
    dsimp [K]; simp_rw [eqn]; rw [sum_add_distrib,←mul_sum,hw1]
  rw [← hKeq]
  change _ ≤ K^n * V x
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul,rollout]
    split_ifs with h
    · rw [mul_one]; apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left h ha]
    · rw [mul_zero]; exact (Real.exp_pos _).le
  | succ n ih =>
    have next (o : ω) : V (nextLoad x (g x o) 0) ≤ fac o * V x := by
      let j := g x o
      have eqn : ∑ i ∈ s, nextLoad x j 0 i = (∑ i ∈ s, x i) + if j ∈ s then 1 else 0 := by
        simp [nextLoad,sum_add_distrib]
      change Real.exp (-a*∑ i ∈ s, nextLoad x j 0 i) ≤ fac o * V x
      rw [eqn,mul_add,Real.exp_add]
      dsimp [fac,V]
      by_cases h : edges o ⊆ s
      · have hj : j ∈ s := h (hge x o); simp [h,hj,mul_comm]
      · by_cases hj : j ∈ s
        · simp only [h,hj,ite_false,ite_true,mul_one,one_mul]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
        · simp [h,hj]
    have H (o : ω) := (ih (nextLoad x (g x o) 0)).trans (mul_le_mul_of_nonneg_left (next o) (pow_nonneg hK n))
    have hh := sum_le_sum (s:= (univ : Finset ω)) (fun o _ => mul_le_mul_of_nonneg_left (H o) (hw o))
    simp only [rollout,mul_sum,pow_succ]
    simp_rw [mul_left_comm (Real.exp (-a*t))]
    apply hh.trans_eq
    calc _ = ∑ o, (w o*fac o)*(K^n*V x) := by apply sum_congr rfl; intros; ring
         _ = _ := by rw [← sum_mul]; change K*(K^n*V x) = _; ring

end MoeStraggler
