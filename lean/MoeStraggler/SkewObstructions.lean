module
public import MoeStraggler.CrossoverObstruction
public import MoeStraggler.HallLimit

@[expose] public section
namespace MoeStraggler
open Filter Topology MeasureTheory ProbabilityTheory Finset Set

private theorem gaussian_box {n : ℕ} (m : Fin n → ℝ) (v : NNReal) {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun i => gaussianReal (m i) v)).real {x | ∃ i, t ≤ |x i-m i|} ≤ (n:ℝ)*(v/t^2) := by
  let P := Measure.pi (fun i => gaussianReal (m i) v)
  let s := fun i => {z : ℝ | t ≤ |z-m i|}
  let box := fun i : Fin n => (fun x : Fin n → ℝ => x i) ⁻¹' s i
  have marg (i : Fin n) : P.real (box i) ≤ v/t^2 := by
    have H := (measurePreserving_eval (fun i => gaussianReal (m i) v) i).measureReal_preimage
      (show NullMeasurableSet (s i) (gaussianReal (m i) v) by apply MeasurableSet.nullMeasurableSet; measurability)
    change P.real (box i)=(gaussianReal (m i) v).real (s i) at H
    rw [H]; have mem : MemLp (fun x : ℝ => x) 2 (gaussianReal (m i) v) := memLp_id_gaussianReal' _ (by norm_num)
    have J := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq mem ht)
    rw [variance_fun_id_gaussianReal,integral_id_gaussianReal,ENNReal.toReal_ofReal (by positivity)] at J
    exact J
  have eqn : {x : Fin n → ℝ | ∃ i, t ≤ |x i-m i|}=⋃ i,box i := by ext; simp [box,s]
  rw [eqn]; apply (measureReal_iUnion_fintype_le _).trans
  exact (sum_le_sum (fun i _ => marg i)).trans_eq (by simp)

/-- Adding a bias equal to the expert count at a single label makes its actual
    conditional Gaussian winner probability tend to one. Both noise variances
    remain fixed. This quantitative bound allows either variance to be zero. -/
theorem dominant_bias_wins {n : ℕ} (i : Fin n) (a b : NNReal) :
    (envLaw a n).real {u | conditionalWinner b (fun j => u j+(if j=i then (n:ℝ) else 0)) i <
      1-64*b/n} ≤ 64*a/n := by
  let N : ℝ := n
  have np : 0 < N := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨i⟩)
  let t := N/8
  have tp : 0 < t := by dsimp [t]; positivity
  have factor (w : NNReal) : N*(w/t^2)=64*w/N := by dsimp [t]; field_simp; ring
  apply (measureReal_mono (μ:=envLaw a n) (s₂:={u | ∃ j, t ≤ |u j-(0:ℝ)|}) ?_).trans
  · exact (gaussian_box (fun _ : Fin n => (0:ℝ)) a tp).trans_eq (factor a)
  intro u fail; change ∃ j, t ≤ |u j-0|; by_contra! good
  let m := fun j => u j+(if j=i then N else 0)
  let P := Measure.pi (fun j => gaussianReal (m j) b)
  let bad := {x : Fin n → ℝ | ∃ j, t ≤ |x j-m j|}
  have mb : MeasurableSet bad := by
    rw [show bad=⋃ j,{x : Fin n → ℝ | t ≤ |x j-m j|} by ext; simp [bad]]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const (((measurable_pi_apply j).sub measurable_const).abs)
  have incl : badᶜ ⊆ winnerSet {i} := by
    intro x hx
    have h (j) : |x j-m j| < t := lt_of_not_ge (fun H => hx ⟨j,H⟩)
    refine ⟨i,mem_singleton_self _,?_⟩; intro j
    by_cases hi : j=i
    · simp [hi]
    · have h1 := (abs_lt.mp (good j)).2; have h2 := (abs_lt.mp (good i)).1
      have h3 := (abs_lt.mp (h j)).2; have h4 := (abs_lt.mp (h i)).1
      simp only [m,if_neg hi,add_zero] at h3; simp [m] at h4
      dsimp only [t] at h1 h2 h3 h4; linarith
  have lower := measureReal_mono (μ:=P) incl
  rw [measureReal_compl mb,probReal_univ] at lower
  have cap : P.real bad ≤ 64*b/N := (gaussian_box m b tp).trans_eq (factor b)
  change P.real (winnerSet {i}) < 1-64*b/N at fail
  linarith

/-- At inverse temperature zero the gate is the normalized weight vector. Positive
    weights alone allow a linear Hall capacity even at this high-temperature endpoint. -/
theorem weighted_zero_temperature_parameter (n : ℕ) {d : ℝ} (hd : 0 < d) :
    let p := fun i => dominantWeights n i/(n+2:ℝ)
    (n+2:ℝ)*(1/2:ℝ)^d ≤ hallCF d p := by
  let p := fun i => dominantWeights n i/(n+2:ℝ)
  have p0 : p 0=1/2 := by dsimp [p,dominantWeights]; simp; field_simp
  have H := le_sup' (fun S : Finset (Fin (n+2)) => mass p S/(S.card:ℝ)^(1/d)) (mem_univ ({0}:Finset (Fin (n+2))))
  simp only [mass,sum_singleton,Finset.card_singleton,Nat.cast_one,Real.one_rpow,div_one,p0] at H
  change _ ≤ ((n+2:ℕ):ℝ)*(hallRoot d p)^d
  push_cast; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) H hd.le) (by positivity)
end MoeStraggler
