module
public import Mathlib

@[expose] public section
namespace MoeStraggler

/-- Deterministic large-deviation variational problem. Its stochastic inputs
    (uniform log-asymptotics of ranked masses) are a separate assertion. -/
def score (d τ u : ℝ) := u^2-d*(max 0 (u-τ))^2

theorem quadratic_peak {d τ : ℝ} (hd : 1 < d) (u : ℝ) (h : τ ≤ u) :
    score d τ u = d*τ^2/(d-1) - (d-1)*(u-d*τ/(d-1))^2 := by
  unfold score; rw [max_eq_right (by linarith)]; field_simp; ring

theorem score_maximum {d τ s : ℝ} (hd : 1 < d) (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    IsGreatest (score d τ '' Set.Icc 0 s) (score d τ (min s (d*τ/(d-1)))) := by
  let v := d*τ/(d-1)
  have den : 0 < d-1 := by linarith
  have hv : τ ≤ v := (le_div_iff₀ den).mpr (by nlinarith)
  have hm : 0 ≤ min s v := le_min hs (hτ.trans hv)
  refine ⟨⟨min s v,⟨hm,min_le_left _ _⟩,rfl⟩,?_⟩
  rintro _ ⟨u,⟨hu,hus⟩,rfl⟩
  by_cases hst : s ≤ τ
  · rw [min_eq_left (hst.trans hv)]
    simpa [score,max_eq_left (sub_nonpos.mpr (hus.trans hst)),max_eq_left (sub_nonpos.mpr hst)]
      using pow_le_pow_left₀ hu hus 2
  · have htm : τ ≤ min s v := le_min (by linarith) hv
    have after (x : ℝ) (hxt : τ ≤ x) (hxs : x ≤ s) :
        score d τ x ≤ score d τ (min s v) := by
      rw [quadratic_peak hd x hxt, quadratic_peak hd _ htm]
      change _ - (d-1)*(x-v)^2 ≤ _ - (d-1)*(min s v-v)^2
      suffices (min s v-v)^2 ≤ (x-v)^2 by nlinarith [mul_le_mul_of_nonneg_left this den.le]
      by_cases hsv : s ≤ v
      · rw [min_eq_left hsv]; nlinarith [mul_nonneg (sub_nonneg.mpr hxs) (by linarith : 0 ≤ 2*v-x-s)]
      · simp [min_eq_right (le_of_not_ge hsv),sq_nonneg]
    by_cases htu : τ ≤ u
    · exact after u htu hus
    · apply le_trans _ (after τ le_rfl (by linarith))
      simp [score,max_eq_left (by linarith : u-τ ≤ 0),pow_le_pow_left₀ hu (le_of_not_ge htu) 2]

theorem rem_branches {d τ s : ℝ} (hd : 1 < d) (hτ : 0 ≤ τ) (_hs : 0 ≤ s) :
    score d τ (min s (d*τ/(d-1))) =
      if d*τ ≤ (d-1)*s then d*τ^2/(d-1)
      else if τ ≤ s then s^2-d*(s-τ)^2 else s^2 := by
  have den : 0 < d-1 := by linarith
  have hv : τ ≤ d*τ/(d-1) := (le_div_iff₀ den).mpr (by nlinarith)
  split_ifs with h g
  · rw [min_eq_right ((div_le_iff₀ den).mpr (by linarith)), quadratic_peak hd _ hv]; ring
  · rw [min_eq_left ((le_div_iff₀ den).mpr (by linarith))]
    simp [score,max_eq_right (sub_nonneg.mpr g)]
  · rw [min_eq_left ((le_div_iff₀ den).mpr (by linarith))]
    simp [score,max_eq_left (by linarith : s-τ ≤ 0)]

theorem rem_curvature_jump {d : ℝ} (hd : 1 < d) :
    (-2*d) - 2*d/(d-1) = -2*d^2/(d-1) := by field_simp; ring

theorem gaussian_multichoice_saddle {a d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 2 ≤ d) :
    IsGreatest (score (d/(1-a^2)) a '' Set.Icc 0 1) (d*a^2/(d-1+a^2)) := by
  have pos : 0 < 1-a^2 := by nlinarith [mul_pos (by linarith : 0 < 1-a) (by linarith : 0 < 1+a)]
  let D := d/(1-a^2)
  have hD : 1 < D := (lt_div_iff₀ pos).mpr (by nlinarith [sq_nonneg a])
  have he : D*a ≤ (D-1)*1 := by
    dsimp [D]; field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ d-2) (by linarith : 0 ≤ 1-a), sq_nonneg (1-a)]
  have h := score_maximum hD ha.le (by norm_num : (0:ℝ) ≤ 1)
  rw [rem_branches hD ha.le (by norm_num : (0:ℝ) ≤ 1), ite_eq_left_iff.mpr (fun h => False.elim (h he))] at h
  convert h using 1
  dsimp [D]; field_simp; ring

theorem gaussian_single_saddle {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsGreatest (score (1/(1-a^2)) a '' Set.Icc 0 1) (2*a/(1+a)) := by
  have pos : 0 < 1-a^2 := by nlinarith [mul_pos (by linarith : 0 < 1-a) (by linarith : 0 < 1+a)]
  let D := 1/(1-a^2)
  have hD : 1 < D := (lt_div_iff₀ pos).mpr (by nlinarith [sq_pos_of_pos ha])
  have he : ¬ D*a ≤ (D-1)*1 := by
    dsimp [D]; field_simp; nlinarith [mul_pos ha (by linarith : 0 < 1-a)]
  have h := score_maximum hD ha.le (by norm_num : (0:ℝ) ≤ 1)
  rw [rem_branches hD ha.le (by norm_num : (0:ℝ) ≤ 1)] at h
  simp only [he,ha1.le,ite_false,ite_true] at h
  convert h using 1
  dsimp [D]; field_simp; ring

/-- For a=√ρ, s=√(1-ρ), v=√(1-θ), this is the root and cost of the rare cut. -/
theorem gaussian_rare_root {a s v : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (unit : a^2+s^2=1) :
    (1-a*((1-s*v)/a))^2/s^2 = v^2 ∧
    ((((1-s*v)/a)-a)/s)^2 = ((s-v)/a)^2 := by
  constructor
  · field_simp; ring
  · have eqn : ((1-s*v)/a-a)/s = (s-v)/a := by field_simp; nlinarith
    rw [eqn]

end MoeStraggler
