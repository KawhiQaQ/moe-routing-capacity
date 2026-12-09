module
public import MoeStraggler.ChoiceProfiles
public import MoeStraggler.StaticPlacement
public import MoeStraggler.PrefixCuts

@[expose] public section
namespace MoeStraggler
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- A finite rank-mass curve. Attaining sets of the two gates may have any overlap. -/
structure RankPower (v : Finset ι) (p : ι → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  upper : ∀ s ⊆ v, mass p s ≤ ((s.card:ℝ)/v.card)^a
  attained : ∀ k ≤ v.card, ∃ s ⊆ v, s.card = k ∧ mass p s = ((k:ℝ)/v.card)^a

private theorem power_line {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hz : 0 < z) :
    x^z ≤ max 1 (y^(z-1)) * (x+y) := by
  let C := max 1 (y^(z-1))
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : y^(z-1) ≤ C := le_max_right _ _
  have h0 : 0 ≤ C := (by linarith : 0 ≤ (1:ℝ)).trans hC
  change _ ≤ C*(x+y)
  by_cases h : 1 ≤ z
  · have hh := Real.rpow_le_rpow_of_exponent_ge' hx hx1 (by norm_num : (0:ℝ) ≤ 1) h
    rw [Real.rpow_one] at hh
    nlinarith [mul_le_mul_of_nonneg_right hC hx,mul_nonneg h0 hy.le]
  have pow_eq (w : ℝ) (hw : 0 < w) : w^z = w^(z-1)*w := by
    convert Real.rpow_add_one hw.ne' (z-1) using 1; ring_nf
  by_cases hxy : x ≤ y
  · have hh := Real.rpow_le_rpow hx hxy hz.le; rw [pow_eq y hy] at hh
    nlinarith [mul_le_mul_of_nonneg_right hC' hy.le,mul_nonneg h0 hx]
  · have xx : 0 < x := hy.trans (lt_of_not_ge hxy)
    rw [pow_eq x xx]
    have hh := (Real.rpow_le_rpow_of_nonpos hy (le_of_not_ge hxy) (by linarith : z-1 ≤ 0)).trans hC'
    nlinarith [mul_le_mul_of_nonneg_right hh hx,mul_nonneg h0 hy.le]

/-- Finite, constant-factor sharp phase law. C=max(1,(R/E)^(a+b-1)).
    The result is uniform over permutations, including independent context rankings. -/
theorem power_law_phase (v : Finset ι) {p q : ι → ℝ} {a b : ℝ}
    (hp : RankPower v p a) (hq : RankPower v q b) (ha : 0 < a) (hb : 0 < b)
    {R : ℕ} (hR : 0 < R) (hRE : R ≤ v.card) :
    let C := max 1 (((R:ℝ)/v.card)^(a+b-1))
    Feasible v p q (C/v.card) R ∧
      ∀ G : ℝ, 0 < G → Feasible v p q (G/v.card) R → C ≤ 3*G := by
  let N : ℝ := v.card
  let y := (R:ℝ)/N
  let C := max 1 (y^(a+b-1))
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (hR.trans_le hRE)
  have hy : 0 < y := div_pos (by exact_mod_cast hR) hN
  have hy1 : y ≤ 1 := (div_le_one hN).mpr (by dsimp [N]; exact_mod_cast hRE)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  change Feasible v p q (C/N) R ∧ ∀ G : ℝ, 0 < G → Feasible v p q (G/N) R → C ≤ 3*G
  constructor
  · apply (product_budget_iff v hp.nonneg hq.nonneg (div_pos hC hN)).mpr
    intro s hs
    let x := (s.card:ℝ)/N
    have hx : 0 ≤ x := div_nonneg (by positivity) hN.le
    have hx1 : x ≤ 1 := (div_le_one hN).mpr (by dsimp [N]; exact_mod_cast card_le_card hs)
    have hi := mul_le_mul (hp.upper s hs) (hq.upper s hs) (mass_nonneg hq.nonneg _) (Real.rpow_nonneg hx _)
    change _ ≤ x^a*x^b at hi
    rw [← Real.rpow_add_of_nonneg hx ha.le hb.le] at hi
    apply hi.trans
    have hh := power_line hx hx1 hy (add_pos ha hb)
    change x^(a+b) ≤ C*(x+y) at hh
    convert hh using 1; dsimp [x,y]; ring
  · intro G hG feas
    have cut := (product_budget_iff v hp.nonneg hq.nonneg (div_pos hG hN)).mp feas
    have norm {f : ι → ℝ} {t : ℝ} (h : RankPower v f t) : mass f v = 1 := by
      obtain ⟨s,hs,hn,he⟩ := h.attained v.card le_rfl
      have : s = v := eq_of_subset_of_card_le hs hn.ge
      subst s; change mass f v = (N/N)^t at he; simpa [hN.ne'] using he
    have full := cut v (Subset.rfl)
    rw [norm hp,norm hq,one_mul] at full
    change 1 ≤ G/N*(N+R) at full
    have sc : G/N*(N+R) = G*(1+y) := by dsimp [y]; field_simp
    rw [sc] at full
    obtain ⟨s,hs,hns,he⟩ := hp.attained R hRE
    obtain ⟨t,ht,hnt,hf⟩ := hq.attained R hRE
    have hh := profile_union_bound v hp.nonneg hq.nonneg (div_pos hG hN) feas hs ht
    rw [he,hf] at hh
    change y^a*y^b ≤ G/N*((s∪t).card+R) at hh
    rw [← Real.rpow_add hy] at hh
    have hsu : ((s∪t).card:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast (show (s∪t).card ≤ 2*R by
      have := card_union_le s t; omega)
    have hh' : y^(a+b) ≤ 3*G*y := by
      calc _ ≤ G/N*((s∪t).card+R) := hh
           _ ≤ G/N*(2*R+R) := mul_le_mul_of_nonneg_left (by linarith) (div_pos hG hN).le
           _ = _ := by dsimp [y]; ring
    have hpow : y^(a+b-1)*y = y^(a+b) := by rw [← Real.rpow_add_one hy.ne']; ring_nf
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left hy1 hG.le]
    · apply (mul_le_mul_iff_of_pos_right hy).mp; rwa [hpow]

/-- Explicit normalized discrete power-law increments, indexed from zero. -/
noncomputable def rankedWeight (N : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (((i+1:ℕ):ℝ)^a-(i:ℝ)^a)/(N:ℝ)^a

theorem ranked_power_example {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    RankPower (range N) (rankedWeight N a) a := by
  have hpos : 0 < (N:ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have anti : Antitone (rankedWeight N a) := by
    apply antitone_nat_of_succ_le; intro i
    have h := (Real.concaveOn_rpow ha.le ha1).slope_anti_adjacent
      (x:=(i:ℝ)) (y:=i+1) (z:=i+1+1) (by simp) (by simp; positivity) (by linarith) (by linarith)
    simp only [add_sub_cancel_left,div_one] at h
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast; simpa using h
  have pref (k : ℕ) : mass (rankedWeight N a) (range k) = ((k:ℝ)/N)^a := by
    unfold mass rankedWeight; rw [← sum_div, Real.div_rpow (by positivity) (by positivity)]
    have h := sum_range_sub (fun n : ℕ => (n:ℝ)^a) k
    simp only [Nat.cast_zero,Real.zero_rpow ha.ne',sub_zero] at h
    rw [h]
  refine ⟨fun i => div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.le_succ i) ha.le)) hpos.le, ?_, ?_⟩
  · intro s _; rw [card_range,← pref]; exact sorted_prefix _ anti s
  · intro k hk; rw [card_range] at hk ⊢
    exact ⟨range k,range_mono hk,card_range _,pref k⟩

/-- Same scaling with real hardware granularity. The guarantee applies to copies
    chosen after the marginal profiles are known. -/
theorem power_law_whole_copies [Fintype ι] {p q : ι → ℝ} {a b : ℝ}
    (hp : RankPower univ p a) (hq : RankPower univ q b) (ha : 0 < a) (hb : 0 < b)
    {R : ℕ} (hR : 0 < R) (hRE : R ≤ Fintype.card ι) :
    let N : ℝ := Fintype.card ι
    let C := max 1 (((R:ℝ)/N)^(a+b-1))
    ∃ n : ι → ℕ, (∀ i, 1 ≤ n i) ∧ (∑ i, n i) ≤ Fintype.card ι+R ∧
      ∀ s : Finset ι, mass p s * mass q s ≤ (2*C/N) * ∑ i ∈ s, (n i:ℝ) := by
  classical
  let N : ℝ := Fintype.card ι
  let C := max 1 (((R:ℝ)/N)^(a+b-1))
  obtain ⟨hf,_⟩ := power_law_phase univ hp hq ha hb hR (by simpa using hRE)
  rw [card_univ] at hf
  obtain ⟨r,hr,hs,hcuts⟩ := hf
  let m := fun i => 1+r i
  have h1 (i : ι) : 1 ≤ m i := by dsimp [m]; linarith [hr i]
  obtain ⟨base,total,each⟩ := round_hardware m h1
  refine ⟨fun i => ⌊m i⌋₊,base,?_,?_⟩
  · have hh : (∑ i, m i) ≤ N+R := by simp [m,sum_add_distrib,N]; exact hs
    have hh' := total.trans hh
    dsimp [N] at hh'
    exact_mod_cast hh'
  · intro s
    have hh := hcuts s (subset_univ _)
    have eqn : ((s.card:ℝ) + ∑ i ∈ s, r i) = ∑ i ∈ s, m i := by simp [m,sum_add_distrib]
    rw [eqn] at hh
    change _ ≤ C/N*(∑ i ∈ s, m i) at hh
    have hnon : 0 ≤ C/N := div_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)) (by dsimp [N]; positivity)
    apply hh.trans
    calc _ ≤ C/N*(2*∑ i ∈ s, (⌊m i⌋₊:ℝ)) := mul_le_mul_of_nonneg_left (each s) hnon
         _ = _ := by ring

end MoeStraggler
