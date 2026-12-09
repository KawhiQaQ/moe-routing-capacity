module
public import MoeStraggler.WinnerRate

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable def peakMass {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  if h : 0<n then univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) p else 0

theorem peakMass_bounds {n : ℕ} (hn : 0<n) (p : Fin n → ℝ) :
    (∀ i, p i ≤ peakMass p) ∧ ∀ y, (∀ i, p i < y) → peakMass p < y := by
  simp only [peakMass,hn,dite_true]
  exact ⟨fun i => le_sup' p (mem_univ i),fun _ h => (sup'_lt_iff _).mpr (fun i _ => h i)⟩

private theorem peak_power_lower {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {y : ℝ} (hy : y < -(1-Real.sqrt a)^2/b) :
    ∀ᶠ x in typical a, (x.1:ℝ)^y < peakMass (conditionalWinner b x.2) := by
  let A := Real.sqrt a
  have hA : 0<A := Real.sqrt_pos.mpr ha
  have eqA : A^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hA1 : A<1 := by nlinarith [show 0<(b:ℝ) from hb,sq_nonneg (A-1)]
  let f := fun c : ℝ => -(1-c)^2/(b:ℝ)
  have hnear : ∀ᶠ c in 𝓝[<] A, y<f c :=
    ((show Continuous f by dsimp [f]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hy)
  obtain ⟨c,⟨hy',hc⟩,hc0⟩ := (hnear.and (self_mem_nhdsWithin (s:=Iio A))).and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hA)) |>.exists
  change c<A at hc
  have hc2 : c^2 < (a:ℝ) := by rw [←eqA]; exact sq_lt_sq' (by linarith) hc
  filter_upwards [env_above ha hc0.le hc2,hot_winner_lower hb hab (hc.trans hA1) hy',
    (typical_size a).eventually_gt_atTop 0] with x hx hp hn
  obtain ⟨i,hi⟩ := hx
  exact (hp i hi.le).trans_le ((peakMass_bounds hn _).1 i)

private theorem peak_power_upper {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {y : ℝ} (hy : -(1-Real.sqrt a)^2/b < y) :
    ∀ᶠ x in typical a, peakMass (conditionalWinner b x.2) < (x.1:ℝ)^y := by
  let A := Real.sqrt a
  have hA : 0<A := Real.sqrt_pos.mpr ha
  have eqA : A^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have hA1 : A<1 := by nlinarith [show 0<(b:ℝ) from hb,sq_nonneg (A-1)]
  let f := fun c : ℝ => -(1-c)^2/(b:ℝ)
  have hnear : ∀ᶠ c in 𝓝[>] A, f c<y :=
    ((show Continuous f by dsimp [f]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hy)
  obtain ⟨c,⟨hy',hc⟩,hc1⟩ := (hnear.and (self_mem_nhdsWithin (s:=Ioi A))).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hA1)) |>.exists
  change A<c at hc
  have hc2 : (a:ℝ)<c^2 := by rw [←eqA]; exact sq_lt_sq' (by linarith) hc
  filter_upwards [env_below ha (hA.trans hc).le hc2,cold_winner_upper hb hab hc1 hy',
    (typical_size a).eventually_gt_atTop 0] with x hx hp hn
  exact (peakMass_bounds hn _).2 _ (fun i => hp i (hx i))

/-- Single-choice microscopic Gaussian straggler exponent for the normalized
    conditional load, converging in probability over fresh Gaussian contexts. -/
theorem gaussian_single_choice_exponent {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    Tendsto (fun x : Environment => Real.log (x.1*peakMass (conditionalWinner b x.2))/Real.log x.1)
      (typical a) (𝓝 (2*Real.sqrt a/(1+Real.sqrt a))) := by
  let z := -(1-Real.sqrt a)^2/(b:ℝ)
  have positive := peak_power_lower ha hb hab (sub_lt_self z zero_lt_one)
  have hlim : Tendsto (fun x : Environment => Real.log (peakMass (conditionalWinner b x.2))/Real.log x.1)
      (typical a) (𝓝 z) := by
    apply tendsto_order.mpr; constructor
    · intro y hy
      filter_upwards [peak_power_lower ha hb hab hy,(typical_size a).eventually_gt_atTop 1] with x h hn
      have hN : (1:ℝ)<x.1 := by exact_mod_cast hn
      apply (lt_div_iff₀ (Real.log_pos hN)).mpr
      simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log (by positivity) h
    · intro y hy
      filter_upwards [peak_power_upper ha hb hab hy,positive,(typical_size a).eventually_gt_atTop 1] with x h hp hn
      have hN : (1:ℝ)<x.1 := by exact_mod_cast hn
      apply (div_lt_iff₀ (Real.log_pos hN)).mpr
      simpa [Real.log_rpow (by positivity : 0<(x.1:ℝ))] using Real.log_lt_log ((by positivity : 0<(x.1:ℝ)^(z-1)).trans hp) h
  have unit : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast hab
  have ha2 := Real.sq_sqrt a.coe_nonneg
  have id : 1+z = 2*Real.sqrt a/(1+Real.sqrt a) := by
    dsimp [z]; field_simp [show (b:ℝ)≠0 from (show 0<(b:ℝ) from hb).ne']; nlinarith [congrArg (fun w : ℝ => w*Real.sqrt a) unit,congrArg (fun w : ℝ => w*Real.sqrt a) ha2]
  rw [←id]
  apply ((tendsto_const_nhds (x:=(1:ℝ))).add hlim).congr'
  filter_upwards [positive,(typical_size a).eventually_gt_atTop 1] with x hp hn
  have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) ((by positivity : 0<(x.1:ℝ)^(z-1)).trans hp).ne',add_div,div_self (Real.log_pos hn').ne']

/-- Above the single-choice phase line every expert fits its fluid capacity, with high probability. -/
theorem gaussian_zero_overflow {a b : NNReal} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {θ : ℝ} (hθ : 1-(1-Real.sqrt a)^2/b < θ) :
    ∀ᶠ x in typical a, (∑ i, max 0 (conditionalWinner b x.2 i - (x.1:ℝ)^(θ-1))) = 0 := by
  filter_upwards [peak_power_upper ha hb hab (by rw [neg_div]; linarith : -(1-Real.sqrt a)^2/b < θ-1),
    (typical_size a).eventually_gt_atTop 0] with x hx hn
  exact sum_eq_zero (fun i _ => max_eq_left (sub_nonpos.mpr (((peakMass_bounds hn _).1 i).trans hx.le)))

end MoeStraggler
