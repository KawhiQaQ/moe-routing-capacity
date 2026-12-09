module
public import MoeStraggler.EdgeCluster

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

/-- No deterministic finite count contains every REM maximizing cut with probability
    tending to one, even strictly past freezing. This is compatible with tightness:
    its bound may depend on the requested failure probability. -/
theorem rem_no_fixed_cluster_bound {d τ : ℝ} (hd : 1<d) (ht : 0≤τ) (K : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, δ≤(envLaw 1 n).real {u |
      ∀ S : Finset (Fin n), hallRoot d (remGate τ ⟨n,u⟩)=mass (remGate τ ⟨n,u⟩) S/(S.card:ℝ)^(1/d) →
        K<S.card} := by
  classical
  let s := 1/d
  have sp : 0<s := one_div_pos.mpr (zero_lt_one.trans hd)
  have s1 : s<1 := (div_lt_one (zero_lt_one.trans hd)).mpr hd
  let r := 1-s
  have rp : 0<r := sub_pos.mpr s1
  have grow := (tendsto_rpow_atTop rp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,large,hm⟩ := ((grow.eventually_gt_atTop ((K:ℝ)^r*Real.exp τ)).and (eventually_gt_atTop 0)).exists
  change (K:ℝ)^r*Real.exp τ<(m:ℝ)^r at large
  obtain ⟨δ,dp,ev⟩ := gaussian_edge_cluster m
  refine ⟨δ,dp,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0,extremeScale_atTop.eventually_gt_atTop 0] with n H hn lpos
  apply H.trans; apply measureReal_mono (μ:=envLaw 1 n) _ (measure_ne_top _ _)
  rintro u ⟨t,T,card,hot,up⟩ S active
  let L := extremeScale n
  let p := remGate τ ⟨n,u⟩
  let Z := remPartition τ u
  let w := Real.exp (τ*L*t)/Z
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have zp : 0<Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have wp : 0<w := div_pos (Real.exp_pos _) zp
  have rate (v : ℝ) (vp : 0<v) : v/v^s=v^r := by
    dsimp only [r]; rw [Real.rpow_sub vp,Real.rpow_one]
  have lo (i) (hi : i∈T) : w≤p i := div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hot i hi).le (mul_nonneg ht lpos.le))) zp.le
  have hi (i) : p i≤Real.exp τ*w := by
    dsimp only [w]; rw [←mul_div_assoc,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ zp.le; apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (up i) (mul_nonneg ht lpos.le)
    have e : τ*L*(t+1/L)=τ+τ*L*t := by field_simp [show L≠0 from (show 0<L from lpos).ne'] <;> ring
    exact h.trans_eq e
  have lower : (m:ℝ)^r*w≤hallRoot d p := by
    have H := le_sup' (fun S : Finset (Fin n) => mass p S/(S.card:ℝ)^s) (mem_univ T)
    apply le_trans _ H; rw [card,←rate _ (Nat.cast_pos.mpr hm),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := sum_le_sum (s:=T) (fun i hi => lo i hi); simpa [card,mass] using h
  have pp : 0<hallRoot d p := (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _) wp).trans_le lower
  change hallRoot d p=mass p S/(S.card:ℝ)^s at active
  have hS : S.Nonempty := by by_contra! he; simp [he,mass] at active; linarith
  by_contra! small
  have total := sum_le_sum (s:=S) (fun i _ => hi i)
  simp only [sum_const,nsmul_eq_mul] at total
  have upper : hallRoot d p ≤ ((K:ℝ)^r*Real.exp τ)*w := by
    rw [active]; apply (div_le_div_of_nonneg_right total (by positivity)).trans
    calc _ = ((S.card:ℝ)^r*Real.exp τ)*w := by rw [←rate _ (Nat.cast_pos.mpr hS.card_pos)]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
           (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr small) rp.le) (Real.exp_pos _).le) wp.le
  exact (mul_lt_mul_of_pos_right large wp).not_ge (lower.trans upper)
end MoeStraggler
