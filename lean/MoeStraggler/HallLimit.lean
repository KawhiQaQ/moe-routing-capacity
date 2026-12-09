module
public import MoeStraggler.RandomEnergy
public import MoeStraggler.RenyiBridge

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology

/-- Root of the unnormalized Hall density, taken over the actual expert subsets. -/
noncomputable def hallRoot {n : ℕ} (d : ℝ) (p : Fin n → ℝ) : ℝ :=
  (univ : Finset (Finset (Fin n))).sup' univ_nonempty (fun s => mass p s/(s.card:ℝ)^(1/d))

noncomputable def hallCF {n : ℕ} (d : ℝ) (p : Fin n → ℝ) := n*(hallRoot d p)^d

/-- Sorted labels are just a proof device. The returned bounds concern every subset. -/
theorem hall_moment_bounds {n : ℕ} {d q : ℝ} (conj : d.HolderConjugate q)
    (p : Fin n → ℝ) (hp : ∀ i, 0≤p i) :
    hallRoot d p ≤ (∑ i, p i^q)^(1/q) ∧
    (∑ i, p i^q) ≤ (hallRoot d p)^q * (1+Real.log n) := by
  classical
  let A := hallRoot d p
  have hA : 0 ≤ A := by
    have h := le_sup' (fun s : Finset (Fin n) => mass p s / (s.card:ℝ)^(1/d)) (mem_univ (∅ : Finset (Fin n)))
    change 0 ≤ hallRoot d p; simpa only [hallRoot,mass,sum_empty,zero_div] using h
  constructor
  · apply Finset.sup'_le; intro s _
    by_cases hs : s.Nonempty
    · apply (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast card_pos.mpr hs : 0<(s.card:ℝ)) _)).mpr
      have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f:=fun _ => (1:ℝ)) (g:=p) conj
        (fun _ _ => zero_le_one) (fun i _ => hp i)
      simp only [one_mul,Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at h
      rw [mul_comm]; apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (hp i) _))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Real.rpow_nonneg (hp i) _)) (by positivity [conj.symm.pos])
    · rw [not_nonempty_iff_eq_empty.mp hs]; simp only [mass,sum_empty,zero_div]; exact Real.rpow_nonneg (sum_nonneg (fun i _ => Real.rpow_nonneg (hp i) _)) _
  · let σ := Tuple.sortDesc p
    let f := fun i : ℕ => if h : i<n then p (σ ⟨i,h⟩) else 0
    have hf : ∀ i, 0≤f i := by intro i; dsimp [f]; split_ifs <;> simp [hp]
    have anti : Antitone f := by
      intro i j hij
      dsimp [f]; split_ifs with hi hj
      · exact Tuple.antitone_sortDesc p (show (⟨i,hj⟩:Fin n)≤⟨j,hi⟩ from hij)
      · omega
      · exact hp _
      · rfl
    have pref (k : ℕ) (hk : k≤n) : ∑ i ∈ range k, f i ≤ A*(k:ℝ)^(1/d) := by
      by_cases hk0 : k=0
      · subst k; simp only [range_zero,sum_empty,Nat.cast_zero]; positivity
      let emb : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans σ.toEmbedding
      let s := (univ : Finset (Fin k)).map emb
      have eqc : s.card=k := by simp [s]
      have eqs : mass p s = ∑ i ∈ range k, f i := by
        simp only [mass,s,sum_map]
        rw [←Fin.sum_univ_eq_sum_range f k]
        apply sum_congr rfl; intro i _
        simp [f,emb,i.isLt.trans_le hk,σ]; rfl
      have lower := le_sup' (fun s : Finset (Fin n) => mass p s/(s.card:ℝ)^(1/d)) (mem_univ s)
      change mass p s/(s.card:ℝ)^(1/d) ≤ A at lower
      rw [eqs,eqc] at lower
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp lower
    have h := (renyi_prefix_envelope conj f hf anti n).2 A hA pref
    have seq : ∑ i ∈ range n, (f i)^q = ∑ i, (p i)^q := by
      rw [←Fin.sum_univ_eq_sum_range (fun i => (f i)^q) n]
      simpa [f] using Equiv.sum_comp σ (fun i => (p i)^q)
    have harmonic_bound : ∑ i ∈ range n, (1:ℝ)/(i+1) ≤ 1+Real.log n := by
      simpa [harmonic,Rat.cast_sum,one_div] using harmonic_le_one_add_log n
    rw [seq] at h
    exact h.trans (mul_le_mul_of_nonneg_left harmonic_bound (Real.rpow_nonneg hA _))

private theorem loglog_zero :
    Tendsto (fun n : ℕ => Real.log (1+Real.log n)/Real.log n) atTop (𝓝 0) := by
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' _ _ (show Tendsto (fun n : ℕ => (Real.log 2 + Real.log (Real.log n))/Real.log n) atTop (𝓝 0) by
    simp_rw [add_div]
    have h : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,Function.comp_def] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp L
    simpa using (tendsto_const_nhds.div_atTop (a:=Real.log 2) L).add h)
  · filter_upwards [L.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log n at hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · filter_upwards [L.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log n at hn
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [←Real.log_mul (by norm_num) (by linarith : Real.log n ≠ 0)]
    exact Real.log_le_log (by linarith) (by linarith)

/-- Transfer a participation-moment rate into the exact normalized Hall capacity rate. -/
theorem hall_rate_of_moment {v : NNReal} {d q z : ℝ} (conj : d.HolderConjugate q)
    (p : (x : Environment) → Fin x.1 → ℝ) (hp : ∀ x i, 0≤p x i)
    (pos : ∀ᶠ x in typical v, 0 < ∑ i, (p x i)^q)
    (lim : Tendsto (fun x : Environment => Real.log (∑ i, (p x i)^q)/Real.log x.1) (typical v) (𝓝 z)) :
    Tendsto (fun x : Environment => Real.log (hallCF d (p x))/Real.log x.1) (typical v)
      (𝓝 (1+d/q*z)) := by
  let H := fun x : Environment => hallRoot d (p x)
  let S := fun x : Environment => ∑ i, (p x i)^q
  have eh := (typical_size v).eventually_gt_atTop 1
  have hH : ∀ᶠ x in typical v, 0<H x := by
    filter_upwards [pos] with x hx
    have base : 0≤H x := by
      have h := le_sup' (fun s : Finset (Fin x.1) => mass (p x) s/(s.card:ℝ)^(1/d)) (mem_univ (∅ : Finset (Fin x.1)))
      change 0 ≤ hallRoot d (p x); simpa only [hallRoot,mass,sum_empty,zero_div] using h
    rcases base.eq_or_lt with h|h
    · have h' := (hall_moment_bounds conj (p x) (hp x)).2
      change S x ≤ H x ^ q * _ at h'
      rw [←h,Real.zero_rpow conj.symm.pos.ne',zero_mul] at h'
      exact False.elim (hx.not_ge h')
    · exact h
  have root : Tendsto (fun x : Environment => Real.log (H x)/Real.log x.1) (typical v) (𝓝 (z/q)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun x : Environment => (Real.log (S x)/Real.log x.1 - Real.log (1+Real.log x.1)/Real.log x.1)/q) _ _ by
        simpa [S] using (lim.sub (loglog_zero.comp (typical_size v))).div_const q)
      (lim.div_const q)
    · filter_upwards [pos,hH,eh] with x hS hh hn
      have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
      have hL := Real.log_pos hn'
      have h := Real.log_le_log hS (hall_moment_bounds conj _ (hp x)).2
      rw [Real.log_mul (Real.rpow_pos_of_pos hh _).ne' (by linarith),Real.log_rpow hh] at h
      rw [div_le_iff₀ conj.symm.pos,←sub_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hL]
      change Real.log (S x) - _ ≤ Real.log (H x)*q
      dsimp [S,H] at *; linarith
    · filter_upwards [pos,hH,eh] with x hS hh hn
      have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
      have h := Real.log_le_log hh (hall_moment_bounds conj _ (hp x)).1
      rw [Real.log_rpow hS] at h
      calc _ ≤ (1/q*Real.log (S x))/Real.log x.1 := div_le_div_of_nonneg_right h (Real.log_pos hn').le
           _ = _ := by dsimp [S]; ring
  have hlim := (tendsto_const_nhds (x:=(1:ℝ))).add (root.const_mul d)
  rw [show 1+d/q*z=1+d*(z/q) by ring]
  apply hlim.congr'
  filter_upwards [hH,eh] with x hh hn
  have hn' : (1:ℝ)<x.1 := by exact_mod_cast hn
  dsimp only [hallCF]
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hh _).ne',Real.log_rpow hh,add_div,
    div_self (Real.log_pos hn').ne']; dsimp [H]; ring

end MoeStraggler
