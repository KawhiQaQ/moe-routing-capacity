module
public import MoeStraggler.ObservedPhases

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

private theorem peak_attains {n : ℕ} (hn : 0<n) (p : Fin n → ℝ) : ∃ i, peakMass p=p i := by
  obtain ⟨i,_,H⟩ := exists_mem_eq_sup' (s:=univ) (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) p
  exact ⟨i,by simpa [peakMass,hn] using H⟩

/-- Actual batch peak, normalized by the average load B/E. -/
theorem empirical_single_choice_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) :
    Tendsto (fun y : BatchSample B => Real.log (y.1.1*peakMass (observed y))/Real.log y.1.1)
      (sampled a hb B) (𝓝 (2*Real.sqrt a/(1+Real.sqrt a))) := by
  let z := 2*Real.sqrt a/(1+Real.sqrt a)
  have hz : 0<z := by dsimp [z]; positivity
  let η := z/2
  let F := sampled a hb B
  let p := fun y : BatchSample B => conditionalWinner b y.1.2
  let N := fun y : BatchSample B => (y.1.1:ℝ)
  let A := fun y : BatchSample B => N y*peakMass (p y)
  let V := fun y : BatchSample B => N y*peakMass (observed y)
  have proj := sampled_environment a hb B
  have size := (typical_size a).comp proj
  have lim := (gaussian_single_choice_exponent ha hb hab).comp proj
  have hp : ∀ᶠ y in F, 0<A y := by
    filter_upwards [size.eventually_gt_atTop 0] with y hn
    change 0<y.1.1 at hn
    have hpos : 0<peakMass (p y) := by
      by_contra! H
      have h := sum_nonpos (s:=univ) (fun i _ => ((peakMass_bounds hn (p y)).1 i).trans H)
      have eqn := gaussian_winner_total hn hb y.1.2
      change ∑ i, p y i=1 at eqn
      linarith
    exact mul_pos (Nat.cast_pos.mpr hn) hpos
  have cmp : ∀ᶠ y in F, A y/2≤V y ∧ V y≤2*A y := by
    have hot := lim.eventually (lt_mem_nhds (show η<z from half_lt_self hz))
    filter_upwards [hot,hp,observed_envelope a hb B hB (half_pos hz),size.eventually_gt_atTop 1] with y h hpos H hn
    change 1<y.1.1 at hn
    have hn' : 1<N y := Nat.one_lt_cast.mpr hn
    have hn0 := Nat.zero_lt_one.trans hn
    have eqn : N y*(N y)^(η-1)=(N y)^η := by
      conv_lhs => lhs; rw [←Real.rpow_one (N y)]
      rw [←Real.rpow_add (zero_lt_one.trans hn')]; congr 1; ring
    change η<Real.log (A y)/Real.log (N y) at h
    have hf := (lt_div_iff₀ (Real.log_pos hn')).mp h
    have hot' : (N y)^η < A y := (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) _) hpos).mp
      (by rw [Real.log_rpow (by linarith)]; linarith)
    rw [←eqn] at hot'
    have hi : (N y)^(η-1) ≤ peakMass (p y) := (lt_of_mul_lt_mul_left hot' (by linarith : 0≤N y)).le
    obtain ⟨i,hei⟩ := peak_attains hn0 (p y)
    obtain ⟨j,hej⟩ := peak_attains hn0 (observed y)
    have hl : (N y)^(η-1) ≤ p y i := hi.trans_eq hei
    have low := (H i).2 hl
    have up := (H j).1
    have hj := (peakMass_bounds hn0 (p y)).1 j
    have hj' := (peakMass_bounds hn0 (observed y)).1 i
    change A y/2 ≤ V y ∧ V y ≤ 2*A y
    dsimp only [A,V]; constructor
    · rw [mul_div_assoc,hei]; exact mul_le_mul_of_nonneg_left (low.trans hj') (by linarith)
    · rw [hej]; have H' := up.trans (mul_le_mul_of_nonneg_left (max_le hi hj) (by norm_num : (0:ℝ)≤2))
      linarith [mul_le_mul_of_nonneg_left H' (show 0≤N y by linarith)]
  have H := log_sandwich (F:=F) (N:=N) (A:=A) (Z:=A) (V:=V) (l:=z) (u:=z)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp size) hp lim lim cmp
  exact tendsto_order.mpr H

/-- Above the critical capacity, the probability of any empirical overflow vanishes. -/
theorem empirical_zero_overflow {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n≤B n) {θ : ℝ} (hθ : 2*Real.sqrt a/(1+Real.sqrt a)<θ) :
    ∀ᶠ y in sampled a hb B, empiricalLoss θ y=0 := by
  have H := (empirical_single_choice_exponent ha hb hab B hB).eventually (gt_mem_nhds hθ)
  have size := (typical_size a).comp (sampled_environment a hb B)
  filter_upwards [H,size.eventually_gt_atTop 1] with y h hn
  let n := (y.1.1:ℝ)
  let q := peakMass (observed y)
  change 1<y.1.1 at hn
  have hn' : 1<n := Nat.one_lt_cast.mpr hn
  have hn0 := Nat.zero_lt_one.trans hn
  have hi : q ≤ n^(θ-1) := by
    have hn'' := zero_lt_one.trans hn'
    by_contra! hf
    have hq := (Real.rpow_pos_of_pos hn'' _).trans hf
    change Real.log (n*q)/Real.log n < θ at h
    rw [Real.log_mul hn''.ne' hq.ne'] at h
    have hi := Real.log_lt_log (Real.rpow_pos_of_pos hn'' _) hf
    rw [Real.log_rpow hn''] at hi
    nlinarith [(div_lt_iff₀ (Real.log_pos hn')).mp h]
  exact sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (((peakMass_bounds hn0 _).1 i).trans hi))
end MoeStraggler
