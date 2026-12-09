module
public import MoeStraggler.TokenSampling
public import MoeStraggler.OverflowLimit

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory Set

abbrev BatchSample (B : ℕ → ℕ) := (x : Environment) ×' (Fin (B x.1) → Fin x.1)

noncomputable def conditionalTokens (B : ℕ → ℕ) {b : NNReal} (hb : 0<b) (x : Environment) :
    Measure (Fin (B x.1) → Fin x.1) :=
  if hn : 0<x.1 then Measure.pi (fun _ => (categorical (conditionalWinner b x.2)
    (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2)).toMeasure) else 0

instance (B : ℕ → ℕ) {b : NNReal} (hb : 0<b) (x : Environment) :
    IsFiniteMeasure (conditionalTokens B hb x) := by
  unfold conditionalTokens; split <;> infer_instance

/-- Events whose conditional failure probability vanishes in probability over
    the sampled environment. Each realized batch consists of actual iid token draws. -/
noncomputable def sampled (a : NNReal) {b : NNReal} (hb : 0<b) (B : ℕ → ℕ) :
    Filter (BatchSample B) where
  sets := {s | Tendsto (fun x : Environment => (conditionalTokens B hb x).real {ω | (⟨x,ω⟩ : BatchSample B) ∉ s})
    (typical a) (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst; exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (fun _ h => fun h' => h (hst h'))) hs
  inter_sets := by
    intro s t hs ht
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using hs.add ht)
    intro x; exact (measureReal_mono (μ:=conditionalTokens B hb x) (show
      {ω | (⟨x,ω⟩ : BatchSample B) ∉ s ∩ t} ⊆
      {ω | (⟨x,ω⟩ : BatchSample B) ∉ s} ∪ {ω | (⟨x,ω⟩ : BatchSample B) ∉ t} by
       intro ω h; by_cases H : (⟨x,ω⟩ : BatchSample B) ∈ s
       · exact Or.inr fun ht => h ⟨H,ht⟩
       · exact Or.inl H)).trans (measureReal_union_le _ _)

theorem sampled_environment (a : NNReal) {b : NNReal} (hb : 0<b) (B : ℕ → ℕ) :
    Tendsto (fun y : BatchSample B => y.1) (sampled a hb B) (typical a) := by
  intro s hs; change Tendsto _ _ _
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with x hx
  change 0=(conditionalTokens B hb x).real {ω | x ∉ s}
  simp [hx]

instance sampledNeBot (a : NNReal) {b : NNReal} (hb : 0<b) (B : ℕ → ℕ) : NeBot (sampled a hb B) := by
  constructor; intro h
  have H : (∅ : Set (BatchSample B)) ∈ sampled a hb B := by rw [h]; simp
  change Tendsto (fun x : Environment => (conditionalTokens B hb x).real {ω | (⟨x,ω⟩ : BatchSample B) ∉ (∅ : Set _)}) (typical a) (𝓝 0) at H
  have H1 : Tendsto (fun x : Environment => (conditionalTokens B hb x).real {ω | (⟨x,ω⟩ : BatchSample B) ∉ (∅ : Set _)}) (typical a) (𝓝 1) := by
    apply tendsto_const_nhds.congr'; filter_upwards [(typical_size a).eventually_gt_atTop 0] with x hx
    simp [conditionalTokens,hx,measureReal_def]
  have := tendsto_nhds_unique H H1; norm_num at this

noncomputable def observed {B : ℕ → ℕ} (y : BatchSample B) (i : Fin y.1.1) : ℝ :=
  tokenCount i y.2 / B y.1.1

theorem batch_decay (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, n ≤ B n) {η : ℝ} (hη : 0<η) :
    Tendsto (fun n : ℕ => 2*n*Real.exp (-(B n:ℝ)*(n:ℝ)^(η-1)/8)) atTop (𝓝 0) := by
  have base := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/η) (1/8) (by norm_num)).comp
    ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ (by simpa using base)
  filter_upwards [hB,eventually_gt_atTop 0] with n hn hn0
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
  have hB' : (n:ℝ)≤B n := by exact_mod_cast hn
  rw [←Real.rpow_mul hn'.le,show η*η⁻¹=1 from mul_inv_cancel₀ hη.ne',Real.rpow_one,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity); apply Real.exp_le_exp.mpr
  have eqn : (n:ℝ)*(n:ℝ)^(η-1)=(n:ℝ)^η := by
    conv_lhs => lhs; rw [←Real.rpow_one (n:ℝ)]
    rw [←Real.rpow_add hn']; congr 1; ring
  nlinarith [mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hn'.le (η-1))]

/-- With at least as many tokens as experts, at every positive polynomial capacity
    scale the realized frequencies have a simultaneous two-sided envelope. -/
theorem observed_envelope (a : NNReal) {b : NNReal} (hb : 0<b) (B : ℕ → ℕ)
    (hB : ∀ᶠ n in atTop, n ≤ B n) {η : ℝ} (hη : 0<η) :
    ∀ᶠ y in sampled a hb B, ∀ i,
      observed y i ≤ 2*max ((y.1.1:ℝ)^(η-1)) (conditionalWinner b y.1.2 i) ∧
      (((y.1.1:ℝ)^(η-1)) ≤ conditionalWinner b y.1.2 i → conditionalWinner b y.1.2 i/2 ≤ observed y i) := by
  change Tendsto _ _ _
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ ((batch_decay B hB hη).comp (typical_size a))
  filter_upwards [(typical_size a).eventually_gt_atTop 0,(typical_size a).eventually hB] with x hn hBn
  let p := conditionalWinner b x.2
  let μ := (categorical p (fun _ => measureReal_nonneg) (gaussian_winner_total hn hb x.2)).toMeasure
  have atom (i) : μ.real {i} = p i := by
    dsimp [μ,measureReal_def]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  have hBn' : (0:ℝ)<B x.1 := by exact_mod_cast hn.trans_le hBn
  let T := (x.1:ℝ)^(η-1)
  have H := token_sampling_envelope (B:=B x.1) μ (h:=T) (by dsimp [T]; positivity)
  simp_rw [atom] at H
  apply le_trans _ H
  unfold conditionalTokens; simp only [hn,dite_true]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hbad hg
  apply hbad; intro i
  change tokenCount i ω / B x.1 ≤ 2*max T (p i) ∧ (T≤p i → p i/2 ≤ tokenCount i ω / B x.1)
  constructor
  · apply (div_le_iff₀ hBn').mpr; nlinarith [(hg i).1]
  · intro h; apply (le_div_iff₀ hBn').mpr; nlinarith [(hg i).2 h]

end MoeStraggler
