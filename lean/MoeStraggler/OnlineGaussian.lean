module
public import MoeStraggler.GreedyWindow
public import MoeStraggler.MultiLoss

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory

/-- Conditional probability (sum of the two tail probabilities) that the online
    realized peak lies outside the specified polynomial scale. -/
noncomputable def greedyOutside {n d : ℕ} (B : ℕ) (p : Fin n → ℝ)
    (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n) (lo hi : ℝ) :=
  rollout (choiceWeight p) g 0 (fun y => if ∃ i, (B:ℝ)*(n:ℝ)^(hi-1)≤y i then 1 else 0) B 0 +
  rollout (choiceWeight p) g 0 (fun y => if ∀ i, y i≤(B:ℝ)*(n:ℝ)^(lo-1) then 1 else 0) B 0

theorem hallCF_ge_one {n d : ℕ} (hn : 0<n) (hd : 0<d) (p : Fin n → ℝ) (hp : ∀ i, 0≤p i)
    (h1 : ∑ i,p i=1) : 1≤hallCF (d:ℝ) p := by
  have h := (cut_optimizer hn hd p hp h1).1 univ
  simpa only [hallCF,mass,h1,one_pow,card_univ,Fintype.card_fin,mul_comm (n:ℝ)] using h

/-- Simultaneously growing numbers of experts and tokens. For each fixed number of
    choices, the sequential online peak has the Gaussian exponent in joint probability:
    the conditional tail probability tends to zero in probability over environments. -/
theorem gaussian_empirical_multichoice {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {d : ℕ} (hd : 2≤d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n)
    (g : (n : ℕ) → (Fin n → ℝ) → (Fin d → Fin n) → Fin n)
    (legal : ∀ n x o, g n x o∈choiceSet o)
    (best : ∀ n (x : Fin n → ℝ) o i, i∈choiceSet o → x (g n x o)≤x i) {ε : ℝ} (he : 0<ε) :
    let z := (d:ℝ)*a/(d-1+a)
    Tendsto (fun x : Environment => greedyOutside (B x.1) (conditionalWinner b x.2) (g x.1) (z-ε) (z+ε))
      (typical a) (𝓝 0) := by
  classical
  let z := (d:ℝ)*a/(d-1+a)
  have dd : 0<d := by omega
  have D : (2:ℝ)≤d := by exact_mod_cast hd
  have hz : 0<z := div_pos (mul_pos (by linarith) ha) (by linarith [show 0<(a:ℝ) from ha])
  let δ := min ε z/2
  have hδ : 0<δ := half_pos (lt_min he hz)
  have de : δ<ε := (half_lt_self (lt_min he hz)).trans_le (min_le_left _ _)
  have dz : δ<z := (half_lt_self (lt_min he hz)).trans_le (min_le_right _ _)
  have L := gaussian_multichoice_exponent ha hb hab D
  have size := typical_size a
  let p := fun x : Environment => conditionalWinner b x.2
  let P := fun x : Environment => greedyOutside (B x.1) (p x) (g x.1) (z-ε) (z+ε)
  have nn (x : Environment) : 0≤P x := by
    apply add_nonneg <;> apply rollout_pos _ (fun _ => prod_nonneg (fun _ _ => measureReal_nonneg)) <;> intro y <;> split <;> norm_num
  have decay := (batch_decay B hB (sub_pos.mpr dz)).comp size
  apply squeeze_zero' (Eventually.of_forall nn) _ decay
  filter_upwards [L.eventually (Ioo_mem_nhds (sub_lt_self z hδ) (lt_add_of_pos_right z hδ)),
    size.eventually (power_gap (by linarith : z-ε < z-δ)),size.eventually (power_gap (by linarith : z+δ < z+ε)),
    size.eventually_gt_atTop 1] with x lim low high hn
  let n := x.1
  let N : ℝ := n
  let bsz : ℝ := B n
  let C := hallCF (d:ℝ) (p x)
  let c := C/N
  have hN : 1<N := Nat.one_lt_cast.mpr hn
  have N0 := zero_lt_one.trans hN
  have hn0 := Nat.zero_lt_one.trans hn
  have total := gaussian_winner_total hn0 hb x.2
  have cp : 0<C := zero_lt_one.trans_le (hallCF_ge_one hn0 dd _ (fun _ => measureReal_nonneg) total)
  change z-δ<Real.log C/Real.log N ∧ Real.log C/Real.log N<z+δ at lim
  have small : N^(z-δ)<C := (Real.log_lt_log_iff (Real.rpow_pos_of_pos N0 _) cp).mp (by
    rw [Real.log_rpow N0]; linarith [(lt_div_iff₀ (Real.log_pos hN)).mp lim.1])
  have big : C<N^(z+δ) := (Real.log_lt_log_iff cp (Real.rpow_pos_of_pos N0 _)).mp (by
    rw [Real.log_rpow N0]; linarith [(div_lt_iff₀ (Real.log_pos hN)).mp lim.2])
  have scale (t : ℝ) : N^(t-1)=N^t/N := by rw [Real.rpow_sub N0,Real.rpow_one]
  have b0 : 0≤bsz := Nat.cast_nonneg _
  have cmin : N^(z-δ-1)≤c := by rw [scale]; exact div_le_div_of_nonneg_right small.le N0.le
  have bounds := iid_greedy_hall_window hn0 dd (p x) (fun _ => measureReal_nonneg) total (g n) (legal n) (best n) (B n)
  let w := @choiceWeight n d (p x)
  have wp (o) : 0≤w o := prod_nonneg fun _ _ => measureReal_nonneg
  have high' : 2*bsz*c≤bsz*N^(z+ε-1) := by
    rw [scale]; change 2*bsz*(C/N) ≤ _
    have hdiv := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left big.le (by norm_num : (0:ℝ)≤2)).trans high.le) N0.le
    calc _ = bsz*(2*C/N) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hdiv b0
  have low' : bsz*N^(z-ε-1) ≤ bsz*c/2 := by
    rw [scale]; change _≤bsz*(C/N)/2
    have hh : 2*N^(z-ε)≤C := low.le.trans small.le
    have hdiv := div_le_div_of_nonneg_right hh N0.le
    have hm := mul_le_mul_of_nonneg_left hdiv b0
    linarith only [hm,show bsz*(2*N^(z-ε)/N)=2*(bsz*(N^(z-ε)/N)) by ring]
  have hU := rollout_le w wp (g n) (fun y => if ∃ i, bsz*N^(z+ε-1)≤y i then 1 else 0)
    (fun y => if ∃ i, 2*bsz*c≤y i then 1 else 0) (by
      intro y; split_ifs with h h' h' <;> try norm_num
      obtain ⟨i,hi⟩ := h; exact h' ⟨i,high'.trans hi⟩) (B n) 0
  have hL := rollout_le w wp (g n) (fun y => if ∀ i, y i≤bsz*N^(z-ε-1) then 1 else 0)
    (fun y => if ∀ i, y i≤bsz*c/2 then 1 else 0) (by
      intro y; split_ifs with h h' h' <;> try norm_num
      exact h' (fun i => (h i).trans low')) (B n) 0
  have expb : Real.exp (-bsz*c/8)≤Real.exp (-bsz*N^(z-δ-1)/8) := by
    apply Real.exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_left cmin b0]
  have sumBound : P x ≤ N*Real.exp (-bsz*c/8)+Real.exp (-bsz*c/8) :=
    add_le_add (hU.trans bounds.1) (hL.trans bounds.2)
  apply sumBound.trans
  change _≤2*N*Real.exp (-bsz*N^(z-δ-1)/8)
  calc _ ≤ (N+1)*Real.exp (-bsz*c/8) := by ring_nf; rfl
       _ ≤ _ := mul_le_mul (by linarith) expb (Real.exp_pos _).le (by linarith)
end MoeStraggler
