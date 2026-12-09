module
public import MoeStraggler.GaussianPeak
public import MoeStraggler.NormalizedGate
public import MoeStraggler.REMTransition
public import MoeStraggler.ChoiceProfiles

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory

/-- An independent uniform backup gives normalized critical CF exactly one. -/
theorem uniform_backup_exact {n : ℕ} (hn : 0<n) (p : Fin n → ℝ) (hp : ∀ i, 0≤p i)
    (ht : ∑ i, p i=1) (γ : ℝ) :
    (∀ S : Finset (Fin n), (n:ℝ)*mass p S*((S.card:ℝ)/n) ≤ γ*S.card) ↔ 1≤γ := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have cancel (S : Finset (Fin n)) : (n:ℝ)*mass p S*((S.card:ℝ)/n)=mass p S*S.card := by field_simp
  simp only [cancel]
  constructor
  · intro h; have H := h univ; simp [mass,ht] at H
    by_contra! hf; nlinarith [mul_lt_mul_of_pos_right hf hn']
  · intro h S
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ h; rw [←ht]; exact sum_le_univ_sum_of_nonneg (fun i => hp i)

/-- Arbitrary uniformly bounded static replication (even environment-dependent placement)
    leaves the single-choice Gaussian peak exponent invariant. -/
theorem bounded_replica_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (m : (x : Environment) → Fin x.1 → ℝ) {K : ℝ} (hK : 1≤K)
    (hm : ∀ x i, 1 ≤ m x i ∧ m x i ≤ K) :
    Tendsto (fun x : Environment => Real.log ((x.1:ℝ)*peakMass (fun i => conditionalWinner b x.2 i/m x i))/Real.log x.1)
      (typical a) (𝓝 (2*Real.sqrt a/(1+Real.sqrt a))) := by
  have lim := gaussian_single_choice_exponent ha hb hab
  have lN := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (typical_size a))
  have small : Tendsto (fun x : Environment => Real.log K / Real.log x.1) (typical a) (𝓝 0) :=
    tendsto_const_nhds.div_atTop lN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.sub small) lim
  all_goals
    filter_upwards [(typical_size a).eventually_gt_atTop 1] with x hn
    have hn0 := (Nat.zero_lt_one.trans hn)
    have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
    let p := conditionalWinner b x.2
    let q := fun i => p i/m x i
    have hp (i) : 0≤p i := measureReal_nonneg
    have lo (i) : p i/K≤q i := by apply div_le_div_of_nonneg_left (hp i) (lt_of_lt_of_le zero_lt_one (hm x i).1) (hm x i).2
    have hi (i) : q i≤p i := div_le_self (hp i) (hm x i).1
    have bounds (f : Fin x.1 → ℝ) : ∃ i, peakMass f=f i := by
      obtain ⟨i,_,H⟩ := exists_mem_eq_sup' (s:=univ) (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0)) f
      exact ⟨i,by simpa [peakMass,hn0] using H⟩
    obtain ⟨i,hei⟩ := bounds p
    obtain ⟨j,hej⟩ := bounds q
    have upper := (hi j).trans ((peakMass_bounds hn0 p).1 j)
    have lower := (lo i).trans ((peakMass_bounds hn0 q).1 i)
    rw [←hej] at upper
    rw [←hei] at lower
    have mass1 := gaussian_winner_total hn0 hb x.2
    have pos : 0<peakMass p := by
      by_contra! h
      have z : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => ((peakMass_bounds hn0 p).1 i).trans h
      change ∑ i, p i = 1 at mass1; linarith
    have kpos := lt_of_lt_of_le zero_lt_one hK
    have qpos := (div_pos pos kpos).trans_le lower
    have npos : 0<(x.1:ℝ) := by positivity
  · change _ - _ ≤ _
    rw [←sub_div,←Real.log_div (mul_pos npos pos).ne' kpos.ne']
    apply div_le_div_of_nonneg_right _ (Real.log_pos hn').le
    apply Real.log_le_log (div_pos (mul_pos npos pos) kpos)
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left lower npos.le
  · exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos npos qpos)
      (mul_le_mul_of_nonneg_left upper npos.le)) (Real.log_pos hn').le

/-- At the freezing point both adjacent REM branches have the same first derivative.
    Their genuine second derivatives have the indicated jump. -/
theorem rem_branch_derivatives {d : ℝ} (hd : 1<d) :
    let t := 1-1/d
    let left := fun s : ℝ => d*s^2/(d-1)
    let right := fun s : ℝ => 1-d*(1-s)^2
    HasDerivAt left 2 t ∧ HasDerivAt right 2 t ∧
    deriv (deriv right) t - deriv (deriv left) t = -2*d^2/(d-1) := by
  dsimp only
  have hD : d≠0 := (zero_lt_one.trans hd).ne'
  have hL (s : ℝ) : HasDerivAt (fun s : ℝ => d*s^2/(d-1)) (2*d*s/(d-1)) s := by
    convert (((hasDerivAt_id s).pow 2).const_mul d).div_const (d-1) using 1 <;> simp <;> ring
  have hR (s : ℝ) : HasDerivAt (fun s : ℝ => 1-d*(1-s)^2) (2*d*(1-s)) s := by
    convert (((((hasDerivAt_id s).const_sub 1).pow 2).const_mul d).const_sub 1) using 1 <;> simp <;> ring
  refine ⟨?_,?_,?_⟩
  · convert hL (1-1/d) using 1 <;> field_simp <;> ring
  · convert hR (1-1/d) using 1 <;> field_simp <;> ring
  · rw [show deriv (fun s : ℝ => 1-d*(1-s)^2) = _ from funext (fun s => (hR s).deriv),
      show deriv (fun s : ℝ => d*s^2/(d-1)) = _ from funext (fun s => (hL s).deriv)]
    have A := (((hasDerivAt_id (1-1/d)).const_sub 1).const_mul (2*d)).deriv
    have B := (((hasDerivAt_id (1-1/d)).const_mul (2*d)).div_const (d-1)).deriv
    simp only [id_eq] at A B
    change deriv (fun y : ℝ => 2*d*(1-y)) _ - deriv (fun y : ℝ => 2*d*y/(d-1)) _ = _
    rw [A,B]; field_simp; ring
end MoeStraggler
