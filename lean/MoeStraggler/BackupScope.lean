module
public import MoeStraggler.GreedyTail
public import MoeStraggler.ChoiceFluid
public import MoeStraggler.SampledGate

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology

/-- Distinct, independently sampled batch labels may both concentrate. Even if those
    labels are chosen independently before each batch, their union traps every token. -/
theorem two_hot_backup_obstruction {n : ℕ} (i j : Fin n) {γ : ℝ}
    (cuts : ∀ S : Finset (Fin n), (n:ℝ)*(if i∈S then (1:ℝ) else 0)*(if j∈S then (1:ℝ) else 0)≤γ*S.card) :
    (n:ℝ)/2≤γ := by
  have H := cuts {i,j}; by_cases h : i=j
  · subst j; simp at H; linarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
  · simp [h] at H; linarith

/-- For two equally likely single-choice experts and one extra copy, the continuous
    service split can be exactly 3/2 per expert, while two integer copies cannot
    both exceed the unit base with a total budget of three. -/
theorem integer_capacity_gap :
    (∃ x y : ℝ, 1≤x ∧ 1≤y ∧ x+y=3 ∧ (1:ℝ)≤(2/3)*x ∧ (1:ℝ)≤(2/3)*y) ∧
    (∀ x y : ℕ, 1≤x → 1≤y → x+y=3 → ∀ γ : ℝ, (1:ℝ)≤γ*x → (1:ℝ)≤γ*y → 1≤γ) ∧
    (∀ γ : ℝ, 1≤γ → (1:ℝ)≤γ*2 ∧ (1:ℝ)≤γ*1) := by
  refine ⟨⟨3/2,3/2,by norm_num⟩,?_,?_⟩
  · intro x y hx hy sum γ a b
    have h : x=1 ∨ y=1 := by omega
    rcases h with h|h
    · simpa [h] using a
    · simpa [h] using b
  · intro γ h; constructor <;> linarith

/-- The two distinct integral minimizers for two identical expert loss curves and
    an extra copy. This includes strictly decreasing individual loss curves. -/
theorem integer_sram_tie (L : ℕ → ℝ) :
    ((1,2) : ℕ × ℕ)≠(2,1) ∧ L 1+L 2=L 2+L 1 ∧
    ∀ x y : ℕ, 1≤x → 1≤y → x+y=3 → L 1+L 2 ≤ L x+L y := by
  refine ⟨by decide,add_comm _ _,?_⟩; intro x y hx hy hs
  rcases (show (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]

/-- The exponential moment of an actually uniform independent backup controls the
    finite online peak for every primary expert distribution. -/
theorem uniform_backup_online {n : ℕ} (hn : 0<n) (p : Fin n → ℝ) (hp : ∀ i, 0≤p i) (h1 : ∑ i,p i=1)
    (g : (Fin n → ℝ) → Fin n × Fin n → Fin n)
    (legal : ∀ x o, g x o ∈ ({o.1,o.2} : Finset (Fin n)))
    (best : ∀ (x : Fin n → ℝ) o i, i∈({o.1,o.2} : Finset (Fin n)) → x (g x o)≤x i)
    (B : ℕ) (t : ℝ) :
    rollout (fun o : Fin n × Fin n => p o.1/n) g 0 (fun y => if ∃ i,t≤y i then 1 else 0) B 0 ≤
    (n:ℝ)*Real.exp (-t+(B:ℝ)/n*(Real.exp 1-1)) := by
  classical
  let w := fun o : Fin n × Fin n => p o.1/n
  let e := fun o : Fin n × Fin n => ({o.1,o.2} : Finset (Fin n))
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have total : ∑ o,w o=1 := by
    unfold w; rw [Fintype.sum_prod_type]; simp [←mul_div_assoc,h1,np.ne']
  have cuts (S : Finset (Fin n)) : (∑ o,if e o⊆S then w o else 0) ≤ (1/(n:ℝ))*S.card := by
    have ind (i j : Fin n) : (if e (i,j)⊆S then w (i,j) else 0)=
        (if j∈S then (1:ℝ) else 0)*(if i∈S then p i/n else 0) := by
      by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [e,w,Finset.insert_subset_iff,hi,hj]
    rw [Fintype.sum_prod_type]; simp_rw [ind,←sum_mul]; simp only [sum_boole,filter_mem_eq_inter,univ_inter]
    rw [←mul_sum,←sum_filter,←sum_div,filter_mem_eq_inter,univ_inter]
    have hle : ∑ i∈S,p i≤1 := (sum_le_univ_sum_of_nonneg hp).trans_eq h1
    rw [mul_comm (1/(n:ℝ))]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle np.le) (Nat.cast_nonneg _)
  have H := hall_chernoff w (fun _ => div_nonneg (hp _) np.le) total e g (one_div_nonneg.mpr np.le)
    (show (0:ℝ)≤1 by norm_num) legal best cuts B 0 t
  have HH := mul_le_mul_of_nonneg_left H (Real.exp_pos (-t)).le
  simp only [one_mul,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,expSum,Pi.zero_apply,mul_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at HH
  refine le_trans (le_of_eq ?_) (HH.trans ?_)
  · congr 1; funext y; split_ifs <;> rfl
  · rw [mul_comm (n:ℝ)]; apply mul_le_mul_of_nonneg_right _ np.le
    rw [Real.exp_add]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [show (B:ℝ)/n*(Real.exp 1-1)=B*((1/(n:ℝ))*(Real.exp 1-1)) by ring,Real.exp_nat_mul]
    have non : 0≤1+(1/(n:ℝ))*(Real.exp 1-1) := by have := Real.one_le_exp (by norm_num : (0:ℝ)≤1); positivity
    exact pow_le_pow_left₀ non (by linarith [Real.add_one_le_exp ((1/(n:ℝ))*(Real.exp 1-1))]) _

/-- For every growing batch with B ≥ n, every positive polynomial normalized
    peak threshold is eventually respected with high probability. -/
theorem uniform_backup_zero_exponent (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n)
    (p : (n : ℕ) → Fin n → ℝ) (hp : ∀ n i, 0≤p n i) (h1 : ∀ n, 0<n → ∑ i,p n i=1)
    (g : (n : ℕ) → (Fin n → ℝ) → Fin n × Fin n → Fin n)
    (legal : ∀ n x o, g n x o∈({o.1,o.2} : Finset (Fin n)))
    (best : ∀ n (x : Fin n → ℝ) o i, i∈({o.1,o.2} : Finset (Fin n)) → x (g n x o)≤x i)
    {ε : ℝ} (he : 0<ε) :
    Tendsto (fun n : ℕ => rollout (fun o : Fin n × Fin n => p n o.1/n) (g n) 0
      (fun y => if ∃ i,(B n:ℝ)/n*(n:ℝ)^ε≤y i then 1 else 0) (B n) 0) atTop (𝓝 0) := by
  classical
  have D := batch_decay B hB he
  apply squeeze_zero' (Eventually.of_forall fun n => rollout_pos _ (fun _ => div_nonneg (hp _ _) (Nat.cast_nonneg n)) _ _
    (fun y => by split <;> norm_num) _ _) _ D
  filter_upwards [eventually_gt_atTop 0,((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (2*Real.exp 1)] with n hn hl
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have H := uniform_backup_online hn (p n) (hp n) (h1 n hn) (g n) (legal n) (best n) (B n) ((B n:ℝ)/n*(n:ℝ)^ε)
  refine le_trans (le_of_eq ?_) (H.trans ?_)
  · rfl
  · apply mul_le_mul (by linarith : (n:ℝ)≤2*n) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    rw [Real.rpow_sub np,Real.rpow_one]
    change 2*Real.exp 1 < (n:ℝ)^ε at hl
    have rate : -(n:ℝ)^ε+(Real.exp 1-1)≤ -(n:ℝ)^ε/8 := by linarith [Real.exp_pos 1]
    have HH := mul_le_mul_of_nonneg_left rate (div_nonneg (Nat.cast_nonneg (B n)) np.le)
    convert HH using 1 <;> ring
end MoeStraggler
