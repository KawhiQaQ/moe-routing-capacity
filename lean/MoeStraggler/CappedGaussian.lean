module
public import MoeStraggler.CappedProbability
public import MoeStraggler.WholeTokenPhases

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory

structure ShortestRouter (d : ℕ) where
  choose (n : ℕ) : (Fin n → ℝ) → (Fin d → Fin n) → Fin n
  legal : ∀ n x o,choose n x o∈choiceSet o
  best : ∀ n (x : Fin n → ℝ) o i,i∈choiceSet o → x (choose n x o) ≤ x i

/-- Builds a shortest router for any positive choice count, including repeated labels. -/
noncomputable def shortestRouter {d : ℕ} (hd : 0 < d) : ShortestRouter d := by
  classical
  have inst : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let e := fun {n : ℕ} (x : Fin n → ℝ) (o : Fin d → Fin n) => exists_min_image univ (fun j => x (o j)) univ_nonempty
  refine ⟨fun _ x o => o (e x o).choose,fun _ _ o => mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
  intro n x o i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (e x o).choose_spec.2 j (mem_univ _)

noncomputable def slots (B : ℕ → ℕ) (θ : ℝ) (n : ℕ) := ⌊(B n:ℝ)*(n:ℝ)^(θ-1)⌋₊

/-- Conditional law evaluated on a function of the terminal integer drop count. -/
noncomputable def gaussianCapped {d : ℕ} (b : NNReal) (g : ShortestRouter d) (B : ℕ → ℕ) (θ : ℝ)
    (f : ℕ → ℕ → ℝ) (x : Environment) :=
  cappedEval (choiceWeight (conditionalWinner b x.2)) (onNatLoads (g.choose x.1))
    (slots B θ x.1) (f x.1) (B x.1) 0 0

private noncomputable def dropMean {d : ℕ} (b : NNReal) (g : ShortestRouter d) (B : ℕ → ℕ) (θ : ℝ) (x : Environment) :=
  gaussianCapped b g B θ (fun _ j => (j:ℝ)) x/B x.1

private theorem weights_total {n d : ℕ} {b : NNReal} (hb : 0 < b) (hn : 0 < n) (u : Fin n → ℝ) :
    ∑ o : Fin d → Fin n,choiceWeight (conditionalWinner b u) o=1 := by
  simpa [mass,gaussian_winner_total hn hb u] using iid_cut_identity (d:=d) (conditionalWinner b u) univ

private theorem mean_bounds {d : ℕ} (hd : 0 < d) {b : NNReal} (hb : 0 < b) (g : ShortestRouter d)
    (B : ℕ → ℕ) (θ v : ℝ) (x : Environment) (hn : 0 < x.1) (hB : 0 < B x.1) :
    let p := conditionalWinner b x.2
    let D := dropMean b g B θ x
    let C := slots B θ x.1
    0 ≤ D ∧ D ≤ 1 ∧ cutLoss p d ((x.1:ℝ)^(θ-1)) ≤ D ∧
      (0<C → D ≤ lostMass b v x+(B x.1:ℝ)*(x.1:ℝ)^(v-1)/C) := by
  apply capped_drop_bounds hd _ (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2) _ (fun x o => g.legal _ _ o)
  · intro x o i hi; exact_mod_cast g.best _ (fun j => (x j:ℝ)) o i hi
  · exact hB
  · exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem bulk_mean {a b : NNReal} (hb : 0 < b) (hab : a+b=1) {d : ℕ} (hd : 0 < d)
    (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 0 < B n) {θ : ℝ} (lt : θ<a) :
    Tendsto (dropMean b g B θ) (typical a) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (multichoice_bulk_loss hb hab lt hd) tendsto_const_nhds
  all_goals filter_upwards [(typical_size a).eventually hB,(typical_size a).eventually_gt_atTop 0] with x h hn
  · exact (mean_bounds hd hb g B θ θ x hn h).2.2.1
  · exact (mean_bounds hd hb g B θ θ x hn h).2.1

private theorem dilute_mean {a b : NNReal} (hb : 0 < b) (hab : a+b=1) {d : ℕ} (hd : 0 < d)
    (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop,n ≤ B n) {θ : ℝ} (lt : (a:ℝ)<θ) :
    Tendsto (dropMean b g B θ) (typical a) (𝓝 0) := by
  let v := ((a:ℝ)+θ)/2
  let u := (v+θ)/2
  have lv : (a:ℝ) < v := by dsimp [v]; linarith
  have vt : v < θ := by dsimp [v]; linarith
  have vu : v < u := by dsimp [u]; linarith
  have ut : u < θ := by dsimp [u]; linarith
  have pos : 0 < u := (a.coe_nonneg.trans_lt lv).trans vu
  have size := typical_size a
  have small := (tendsto_rpow_neg_atTop (sub_pos.mpr vu)).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp size)
  have limit := (dilute_loss hb hab lv).add small
  simp only [add_zero] at limit
  apply squeeze_zero' _ _ limit
  · filter_upwards [size.eventually hB,size.eventually_gt_atTop 0] with x h hn
    exact (mean_bounds hd hb g B θ v x hn (hn.trans_le h)).1
  · filter_upwards [size.eventually hB,size.eventually_gt_atTop 0,size.eventually (shifted_cap B hB pos ut)] with x h hn floor
    let N : ℝ := x.1
    let M : ℝ := B x.1
    let C := slots B θ x.1
    have mp : 0 < M := Nat.cast_pos.mpr (hn.trans_le h)
    have np : 0 < N := Nat.cast_pos.mpr hn
    have cap : N^(u-1)*M ≤ C := (le_div_iff₀ mp).mp floor
    have cp : (0:ℝ)<C := (mul_pos (Real.rpow_pos_of_pos np _) mp).trans_le cap
    apply ((mean_bounds hd hb g B θ v x hn (hn.trans_le h)).2.2.2 (Nat.cast_pos.mp cp)).trans
    apply add_le_add_right; apply (div_le_iff₀ cp).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left cap (Real.rpow_nonneg np.le (-(u-v))))
    change M*N^(v-1) ≤ N^(-(u-v))*(N^(u-1)*M)
    rw [←mul_assoc,←Real.rpow_add np,show -(u-v)+(u-1)=v-1 by ring,mul_comm]

/-- Below the bulk line the fraction dropped by the actual capped router tends to one
    in probability over batches and conditional iid token streams. -/
theorem capped_gaussian_collapse {a b : NNReal} (hb : 0 < b) (hab : a+b=1) {d : ℕ} (hd : 0 < d)
    (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 0 < B n) {θ ε : ℝ} (low : θ<a) (ep : 0 < ε) :
    Tendsto (gaussianCapped b g B θ (fun n j => if (j:ℝ)/B n ≤ 1-ε then 1 else 0)) (typical a) (𝓝 0) := by
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub (bulk_mean hb hab hd g B hB low)).div_const ε
  simp only [sub_self,zero_div] at lim
  apply squeeze_zero' _ _ lim
  all_goals filter_upwards [(typical_size a).eventually hB,(typical_size a).eventually_gt_atTop 0] with x h hn
  all_goals have H := (capped_markov (choiceWeight (conditionalWinner b x.2)) (fun _ => prod_nonneg fun _ _ => measureReal_nonneg)
    (weights_total (d:=d) hb hn _) (onNatLoads (g.choose x.1)) (slots B θ x.1) _ h ep).2
  · exact H.1
  · exact H.2

/-- Above the bulk line, the actual dropped fraction tends to zero, including the
    intermediate phase in which the probability of some drop still tends to one. -/
theorem capped_gaussian_dilute {a b : NNReal} (hb : 0 < b) (hab : a+b=1) {d : ℕ} (hd : 0 < d)
    (g : ShortestRouter d) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop,n ≤ B n) {θ ε : ℝ} (low : (a:ℝ)<θ) (ep : 0 < ε) :
    Tendsto (gaussianCapped b g B θ (fun n j => if ε ≤ (j:ℝ)/B n then 1 else 0)) (typical a) (𝓝 0) := by
  have lim := (dilute_mean hb hab hd g B hB low).div_const ε
  simp only [zero_div] at lim
  apply squeeze_zero' _ _ lim
  all_goals filter_upwards [(typical_size a).eventually hB,(typical_size a).eventually_gt_atTop 0] with x h hn
  all_goals have H := (capped_markov (choiceWeight (conditionalWinner b x.2)) (fun _ => prod_nonneg fun _ _ => measureReal_nonneg)
    (weights_total (d:=d) hb hn _) (onNatLoads (g.choose x.1)) (slots B θ x.1) _ (hn.trans_le h) ep).1
  · exact H.1
  · exact H.2
end MoeStraggler
