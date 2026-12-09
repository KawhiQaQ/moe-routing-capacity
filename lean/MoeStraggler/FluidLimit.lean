module
public import MoeStraggler.GreedyTail

@[expose] public section
namespace MoeStraggler
open Filter Topology Finset Set
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]

private theorem tilt_decay (p s k : ℝ) (hp : 0 ≤ p) (hm : p ≤ 1) (h : k+p*s < 0) :
    ∃ a : ℝ, 0<a ∧ 0 ≤ Real.exp (k*a)*(1+p*(Real.exp (s*a)-1)) ∧
      Real.exp (k*a)*(1+p*(Real.exp (s*a)-1)) < 1 := by
  let f := fun t : ℝ => Real.exp (k*t)*(1+p*(Real.exp (s*t)-1))
  have D : HasDerivAt f (k+p*s) 0 := by
    dsimp [f]
    convert ((((hasDerivAt_id (0:ℝ)).const_mul k).exp).mul
      (((((hasDerivAt_id (0:ℝ)).const_mul s).exp.sub_const 1).const_mul p).const_add 1)) using 1 <;> first | (ext t <;> dsimp <;> ring) | (simp <;> ring)
  obtain ⟨a,ha,ha'⟩ := ((D.tendsto_slope_zero_right.eventually (gt_mem_nhds h)).and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  change 0<a at ha'
  simp only [zero_add,smul_eq_mul] at ha
  have hf0 : f 0=1 := by simp [f]
  rw [hf0] at ha
  have hall := (mul_neg_iff.mp ha).resolve_right (fun hh => (inv_pos.mpr ha').not_gt hh.1)
  refine ⟨a,ha',mul_nonneg (Real.exp_pos _).le ?_,by linarith [hall.2]⟩
  nlinarith [mul_nonneg hp (Real.exp_pos (s*a)).le]

omit [Fintype ι] in
theorem rollout_pos (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (g : (ι → ℝ) → ω → ι) (F : (ι → ℝ) → ℝ) (hf : ∀ x, 0 ≤ F x) (n : ℕ) (x : ι → ℝ) :
    0 ≤ rollout w g 0 F n x := by
  induction n generalizing x with
  | zero => exact hf _
  | succ n ih => exact sum_nonneg fun o _ => mul_nonneg (hw o) (ih _)

omit [Fintype ι] in
theorem rollout_le (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (g : (ι → ℝ) → ω → ι)
    (F G : (ι → ℝ) → ℝ) (h : ∀ x, F x ≤ G x) (n : ℕ) (x : ι → ℝ) :
    rollout w g 0 F n x ≤ rollout w g 0 G n x := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih => exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (hw o)

/-- Convergence in probability of the online peak per arrival to a tight Hall density.
    The two probabilities are evaluated under iid arrivals, from an empty batch. -/
theorem greedy_fluid_limit (w : ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    (edges : ω → Finset ι) (g : (ι → ℝ) → ω → ι) {c ε : ℝ} (hc : 0 ≤ c) (he : 0<ε)
    (hge : ∀ x o, g x o ∈ edges o) (hmin : ∀ (x : ι → ℝ) o i, i ∈ edges o → x (g x o) ≤ x i)
    (cuts : ∀ S : Finset ι, (∑ o, if edges o ⊆ S then w o else 0) ≤ c*S.card)
    (S : Finset ι) (hs : S.Nonempty)
    (tight : (∑ o, if edges o ⊆ S then w o else 0) = c*S.card) :
    Tendsto (fun n : ℕ => rollout w g 0 (fun y => if ∃ i, (c+ε)*n ≤ y i then 1 else 0) n 0)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => rollout w g 0 (fun y => if ∀ i, y i ≤ (c-ε)*n then 1 else 0) n 0)
      atTop (𝓝 0) := by
  classical
  have hk : (1:ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  have hP : c*S.card ≤ 1 := by
    rw [←tight,←hw1]; exact sum_le_sum fun o _ => by split_ifs <;> simp [hw]
  have hc1 : c ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hk hc]
  have pos (n : ℕ) (A : (ι → ℝ) → Prop) [DecidablePred A] :
      0 ≤ rollout w g 0 (fun y => if A y then 1 else 0) n 0 :=
    rollout_pos w hw g _ (fun y => by split_ifs <;> norm_num) _ _
  constructor
  · obtain ⟨a,ha,h0,h1⟩ := tilt_decay c 1 (-(c+ε)) hc hc1 (by linarith)
    simp only [one_mul] at h0 h1
    apply squeeze_zero (fun n => pos n _) _ ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const
      (expSum a (0 : ι → ℝ)) |> fun H => by simpa using H)
    intro n
    have H := hall_chernoff w hw hw1 edges g hc ha.le hge hmin cuts n 0 ((c+ε)*n)
    have H' := mul_le_mul_of_nonneg_left H (Real.exp_pos (-(a*((c+ε)*n)))).le
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at H'
    convert H' using 1
    rw [mul_pow,←Real.exp_nat_mul]; ring_nf
  · let p := c*(S.card:ℝ)
    let k := (S.card:ℝ)*(c-ε)
    obtain ⟨a,ha,h0,h1⟩ := tilt_decay p (-1) k (mul_nonneg hc (by positivity)) hP
      (by dsimp [k,p]; nlinarith [mul_pos (by linarith : (0:ℝ)<S.card) he])
    simp only [neg_one_mul] at h0 h1
    apply squeeze_zero (fun n => pos n _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    intro n
    have lower := forced_chernoff w hw hw1 edges g hge S ha.le n 0 (k*n)
    rw [tight] at lower
    simp only [Pi.zero_apply,sum_const_zero,mul_zero,Real.exp_zero,mul_one] at lower
    have hle := rollout_le w hw g (fun y => if ∀ i, y i ≤ (c-ε)*n then 1 else 0)
      (fun y => if ∑ i ∈ S, y i ≤ k*n then 1 else 0) (by
        intro y; split_ifs with hi hsum hsum
        · rfl
        · exfalso; apply hsum
          calc ∑ i ∈ S, y i ≤ ∑ _i ∈ S, (c-ε)*n := sum_le_sum fun i _ => hi i
               _ = k*n := by simp [k,mul_assoc]
        · norm_num
        · rfl) n 0
    apply hle.trans
    have H := mul_le_mul_of_nonneg_left lower (Real.exp_pos (a*(k*n))).le
    rw [←mul_assoc,←Real.exp_add,show a*(k*n)+(-a)*(k*n)=0 by ring,Real.exp_zero,one_mul] at H
    convert H using 1
    rw [mul_pow,←Real.exp_nat_mul]; dsimp [p]; ring_nf
end MoeStraggler
