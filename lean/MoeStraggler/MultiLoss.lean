module
public import MoeStraggler.OverflowLimit
public import MoeStraggler.ChoiceFluid

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory

/-- Fractional Hall deficiency for a given batch law and capacity per expert. -/
noncomputable def cutLoss {n : ℕ} (p : Fin n → ℝ) (d : ℕ) (c : ℝ) :=
  (univ : Finset (Finset (Fin n))).sup' univ_nonempty (fun S => (mass p S)^d-c*S.card)

private theorem deficiency_bounds {n d : ℕ} (hd : 0<d) (p : Fin n → ℝ) (hp : ∀ i, 0≤p i)
    (h1 : ∑ i,p i=1) {c : ℝ} (hc : 0≤c) :
    let D := ∑ i, max 0 (p i-c)
    0≤cutLoss p d c ∧ D^d-(1-D)≤cutLoss p d c ∧ cutLoss p d c≤D ∧ D≤1 := by
  classical
  let D := ∑ i, max 0 (p i-c)
  let S := univ.filter fun i => c<p i
  have mass1 (v : Finset (Fin n)) : mass p v≤1 := by rw [←h1]; exact sum_le_univ_sum_of_nonneg hp
  have hot : D=mass p S-c*S.card := by
    have ind (i : Fin n) : max 0 (p i-c)=if c<p i then p i-c else 0 := by
      split_ifs with h
      · exact max_eq_right (sub_nonneg.mpr h.le)
      · exact max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
    dsimp only [D]; simp_rw [ind]; rw [←sum_filter,sum_sub_distrib]; simp [mass,S,mul_comm]
  have nn := le_sup' (fun v : Finset (Fin n) => (mass p v)^d-c*v.card) (mem_univ (∅ : Finset (Fin n)))
  have l := le_sup' (fun v : Finset (Fin n) => (mass p v)^d-c*v.card) (mem_univ S)
  have d0 : 0≤D := sum_nonneg fun _ _ => le_max_left _ _
  have p0 : D ≤ mass p S := hot.le.trans (sub_le_self _ (mul_nonneg hc (Nat.cast_nonneg _)))
  change (mass p ∅)^d-c*(∅ : Finset (Fin n)).card ≤ cutLoss p d c at nn
  refine ⟨by simpa only [mass,sum_empty,zero_pow hd.ne',card_empty,Nat.cast_zero,mul_zero,sub_zero] using nn,?_,?_,p0.trans (mass1 S)⟩
  · apply le_trans _ l
    have h := pow_le_pow_left₀ d0 p0 d
    linarith [hot,mass1 S]
  · apply sup'_le; intro v _
    have hpow : (mass p v)^d ≤ mass p v := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hk,pow_succ]; exact mul_le_of_le_one_left (mass_nonneg hp _) (pow_le_one₀ (mass_nonneg hp _) (mass1 v))
    have H : mass p v-c*v.card = ∑ i∈v,(p i-c) := by simp [mass,sum_sub_distrib,mul_comm]
    apply (sub_le_sub_right hpow _).trans; rw [H]
    exact (sum_le_sum (fun i _ => le_max_right 0 (p i-c))).trans
      (sum_le_univ_sum_of_nonneg (fun i => le_max_left 0 (p i-c)))

theorem multichoice_bulk_loss {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (low : θ<a)
    {d : ℕ} (hd : 0<d) : Tendsto (fun x : Environment => cutLoss (conditionalWinner b x.2) d ((x.1:ℝ)^(θ-1)))
      (typical a) (𝓝 1) := by
  have L := gaussian_bulk_collapse hb hab low
  have lower := (L.pow d).sub ((tendsto_const_nhds (x:=(1:ℝ))).sub L)
  simp only [one_pow,sub_self,sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower L
  all_goals filter_upwards [(typical_size a).eventually_gt_atTop 0] with x hn
  · exact (deficiency_bounds hd _ (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))).2.1
  · exact (deficiency_bounds hd _ (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))).2.2.1

theorem dilute_loss {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (low : (a:ℝ)<θ) :
    Tendsto (lostMass b θ) (typical a) (𝓝 0) := by
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  let f := fun q : ℝ => q*a/((b:ℝ)+q*a)
  have hden : (b:ℝ)+1*a≠0 := by linarith
  have hf : ContinuousAt f 1 := by dsimp [f]; fun_prop (disch:=assumption)
  have hf1 : f 1<θ := by dsimp [f]; rw [one_mul,add_comm,unit,div_one]; exact low
  obtain ⟨q,H,hq⟩ := (((hf.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))).eventually (gt_mem_nhds hf1)).and self_mem_nhdsWithin).exists
  change 1<q at hq
  let z := 1-q/(b+q*a)+(θ-1)*(1-q)
  have den : 0<(b:ℝ)+q*a := add_pos_of_pos_of_nonneg hb (mul_nonneg (zero_lt_one.trans hq).le a.coe_nonneg)
  have eqn : z=(1-q)*(θ-f q) := by
    dsimp [z,f]; field_simp; nlinarith [congrArg (fun w : ℝ => q*w) unit]
  have neg : z<0 := eqn.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hq) (sub_pos.mpr H))
  have L : Tendsto (fun n : ℕ => (n:ℝ)^(z/2)) atTop (𝓝 0) := by
    apply Tendsto.comp (g:=fun t : ℝ => t^(z/2)) _ tendsto_natCast_atTop_atTop
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(z/2))
  exact squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => le_max_left _ _)
    ((loss_upper hb hab hq.le (by change z<z/2; linarith)).mono (fun _ h => h.le)) (L.comp (typical_size a))

theorem multichoice_dilute_loss {a b : NNReal} (hb : 0<b) (hab : a+b=1) {θ : ℝ} (low : (a:ℝ)<θ)
    {d : ℕ} (hd : 0<d) : Tendsto (fun x : Environment => cutLoss (conditionalWinner b x.2) d ((x.1:ℝ)^(θ-1)))
      (typical a) (𝓝 0) := by
  apply squeeze_zero' _ _ (dilute_loss hb hab low)
  all_goals filter_upwards [(typical_size a).eventually_gt_atTop 0] with x hn
  · exact (deficiency_bounds hd _ (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))).1
  · exact (deficiency_bounds hd _ (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))).2.2.1

private theorem loss_zero_iff {n d : ℕ} (hn : 0<n) (hd : 0<d) (p : Fin n → ℝ)
    (hp : ∀ i, 0≤p i) (h1 : ∑ i,p i=1) {c : ℝ} (hc : 0≤c) :
    cutLoss p d c=0 ↔ hallCF (d:ℝ) p≤n*c := by
  have N : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨cuts,S,hs,tight⟩ := cut_optimizer hn hd p hp h1
  unfold hallCF; rw [mul_le_mul_iff_right₀ N]
  have nn := (deficiency_bounds hd p hp h1 hc).1
  constructor
  · intro eqn
    have H := le_sup' (fun v : Finset (Fin n) => (mass p v)^d-c*v.card) (mem_univ S)
    change _≤cutLoss p d c at H; rw [eqn,tight] at H
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hs.card_pos : (0:ℝ)<S.card)).mp; linarith
  · intro cap; apply le_antisymm _ nn; apply sup'_le; intro v _
    exact sub_nonpos.mpr ((cuts v).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)))

/-- On either strict side of the Hall line, the exact fluid deficiency is eventually
    positive or zero with high probability. Combine with the two mass-limit theorems. -/
theorem multichoice_loss_threshold {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {d : ℕ} (hd : 2≤d) (θ : ℝ) (off : θ≠(d:ℝ)*a/(d-1+a)) :
    ∀ᶠ x : Environment in typical a, (0<cutLoss (conditionalWinner b x.2) d ((x.1:ℝ)^(θ-1)) ↔ θ<(d:ℝ)*a/(d-1+a)) := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  have H := gaussian_multichoice_exponent ha hb hab hd'
  let γ := (d:ℝ)*a/(d-1+a)
  have hpos : 0<γ := div_pos (mul_pos (by linarith) ha) (by linarith [show 0<(a:ℝ) from ha])
  have comp : ∀ᶠ x in typical a, (θ<Real.log (hallCF (d:ℝ) (conditionalWinner b x.2))/Real.log x.1 ↔ θ<γ) := by
    rcases lt_or_gt_of_ne off with h|h
    · filter_upwards [H.eventually (lt_mem_nhds h)] with x hx; exact iff_of_true hx h
    · filter_upwards [H.eventually (gt_mem_nhds h)] with x hx; exact iff_of_false hx.not_gt h.not_gt
  filter_upwards [comp,H.eventually (lt_mem_nhds hpos),(typical_size a).eventually_gt_atTop 1] with x cmp pos hn
  let N : ℝ := x.1
  have hN : 1<N := Nat.one_lt_cast.mpr hn
  have L := Real.log_pos hN
  let p := conditionalWinner b x.2
  let C := hallCF (d:ℝ) p
  have posC : 0<C := by
    have root : 0≤hallRoot (d:ℝ) p := by
      have H0 := le_sup' (fun s : Finset (Fin x.1) => mass p s/(s.card:ℝ)^(1/(d:ℝ))) (mem_univ (∅ : Finset (Fin x.1)))
      change mass p ∅ / _ ≤ hallRoot (d:ℝ) p at H0
      simpa only [mass,sum_empty,zero_div] using H0
    have nn : 0≤C := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg root _)
    rcases nn.eq_or_lt with he|he
    · change 0<Real.log C/Real.log N at pos; simp [←he] at pos
    · exact he
  have nn := (deficiency_bounds (by omega : 0<d) p (fun _ => measureReal_nonneg) (gaussian_winner_total (Nat.zero_lt_one.trans hn) hb _) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))).1
  change 0<cutLoss p d (N^(θ-1)) ↔ _
  have iff0 := loss_zero_iff (Nat.zero_lt_one.trans hn) (by omega : 0<d) p (fun _ => measureReal_nonneg) (gaussian_winner_total (Nat.zero_lt_one.trans hn) hb _) (Real.rpow_nonneg (Nat.cast_nonneg x.1) (θ-1))
  have posiff : 0<cutLoss p d (N^(θ-1)) ↔ N*N^(θ-1)<C := by
    rw [lt_iff_le_and_ne,iff_true_intro nn,true_and,ne_comm]; exact iff0.not.trans not_le
  rw [posiff]
  have iden : N*N^(θ-1)=N^θ := by
    conv_lhs => lhs; rw [←Real.rpow_one N]
    rw [←Real.rpow_add (zero_lt_one.trans hN)]; congr 1; ring
  apply Iff.trans _ cmp
  change (N*N^(θ-1)<C ↔ θ<Real.log C/Real.log N)
  rw [iden,lt_div_iff₀ L,←Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hN) θ) posC,Real.log_rpow (zero_lt_one.trans hN),mul_comm θ]
end MoeStraggler
