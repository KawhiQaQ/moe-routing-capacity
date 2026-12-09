module
public import MoeStraggler.WinnerIntegral

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

noncomputable def windowReference {n : ℕ} (μ : Fin n → Measure ℝ) (D : Set ℝ) :=
  ∫ t in D, gaussianPDFReal 0 1 t * ∏ i, (μ i).real (Iic t)

/-- Convert one-dimensional Gaussian hazard comparisons into simultaneous bounds
    for the actual windowed winner probabilities, keeping a common normalizer. -/
theorem window_hazard_comparison {n : ℕ} (m : Fin n → ℝ) (v : Fin n → NNReal)
    (hv : ∀ i, 0<v i) (D : Set ℝ) (hD : MeasurableSet D) (q e : Fin n → ℝ)
    (H : ∀ i t, t∈D → let F := (gaussianReal (m i) (v i)).real (Iic t)
      |gaussianPDFReal (m i) (v i) t / gaussianPDFReal 0 1 t - q i*F| ≤ e i*F) :
    let μ := fun i => gaussianReal (m i) (v i)
    let A := windowReference μ D
    0≤A ∧ ∀ i, |bandWinner μ D i - q i*A| ≤ e i*A := by
  let μ := fun i => gaussianReal (m i) (v i)
  let F := fun i t => (μ i).real (Iic t)
  let prodF := fun (s : Finset (Fin n)) t => ∏ i ∈ s, F i t
  let G := fun t => gaussianPDFReal 0 1 t * prodF univ t
  have integral (s : Finset (Fin n)) (z : ℝ) (σ : NNReal) :
      Integrable (fun t => gaussianPDFReal z σ t*prodF s t) := by
    have mF (i) : Measurable (F i) := (show Monotone (F i) from fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)).measurable
    apply (integrable_gaussianPDFReal z σ).mul_bdd (c:=1)
    · exact (Finset.measurable_fun_prod _ (fun i _ => mF i)).aestronglyMeasurable
    · filter_upwards with t; rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun _ _ => measureReal_nonneg)]
      exact prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
  have Gint : Integrable G := integral univ 0 1
  have repr (i : Fin n) : bandWinner μ D i =
      ∫ t in D, gaussianPDFReal (m i) (v i) t*prodF (univ.erase i) t := by
    rw [band_winner_integral μ D hD,←integral_indicator hD,integral_gaussianReal_eq_integral_smul (hv i).ne',
      ←integral_indicator hD]
    apply integral_congr_ae; filter_upwards with t
    by_cases h : t∈D <;> simp [h,smul_eq_mul,prodF,F,μ]
  have Gpos (t) : 0≤G t := mul_nonneg (gaussianPDFReal_nonneg ..) (prod_nonneg fun _ _ => measureReal_nonneg)
  refine ⟨integral_nonneg Gpos,?_⟩
  intro i
  let J := fun t => gaussianPDFReal (m i) (v i) t * prodF (univ.erase i) t
  have cmp (t : ℝ) (ht : t∈D) : (q i-e i)*G t ≤ J t ∧ J t≤(q i+e i)*G t := by
    have h := abs_le.mp (H i t ht)
    let φ := gaussianPDFReal 0 1 t
    have pos : 0<φ := gaussianPDFReal_pos _ _ _ (by norm_num)
    change -(e i*F i t) ≤ gaussianPDFReal (m i) (v i) t/φ-q i*F i t ∧
      gaussianPDFReal (m i) (v i) t/φ-q i*F i t≤e i*F i t at h
    have lo := (le_div_iff₀ pos).mp (show (q i-e i)*F i t≤gaussianPDFReal (m i) (v i) t/φ by linarith [h.1])
    have hi := (div_le_iff₀ pos).mp (show gaussianPDFReal (m i) (v i) t/φ≤(q i+e i)*F i t by linarith [h.2])
    have factor : prodF univ t=F i t*prodF (univ.erase i) t :=
      (mul_prod_erase univ (fun j => F j t) (mem_univ i)).symm
    have nn : 0≤prodF (univ.erase i) t := prod_nonneg fun _ _ => measureReal_nonneg
    dsimp only [G,J]; rw [factor]
    constructor
    · have hh := mul_le_mul_of_nonneg_right lo nn
      change _ ≤ gaussianPDFReal _ _ _ * _; dsimp [φ] at hh; linarith
    · have hh := mul_le_mul_of_nonneg_right hi nn
      dsimp [φ] at hh; linarith
  have jInt : Integrable J := integral _ _ _
  have low := setIntegral_mono_on (Gint.const_mul (q i-e i)).integrableOn jInt.integrableOn hD (fun t h => (cmp t h).1)
  have high := setIntegral_mono_on jInt.integrableOn (Gint.const_mul (q i+e i)).integrableOn hD (fun t h => (cmp t h).2)
  rw [integral_const_mul] at low high
  change |bandWinner μ D i-q i*(∫ t in D, G t)|≤e i*(∫ t in D, G t)
  rw [repr]; change |(∫ t in D,J t)-q i*(∫ t in D,G t)|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Mass conservation fixes the scalar in the windowed hazard comparison.
    q and error are in units of probability per expert. -/
theorem normalized_window_error {ι : Type*} [Fintype ι] (p band q e : ι → ℝ) {A η : ℝ}
    (hA : 0≤A) (hη : 0≤η) (hη' : η≤1/8) (hp : ∑ i,p i=1) (hq : ∀ i, 0≤q i)
    (bLe : ∀ i, band i≤p i) (bMass : 1-η≤∑ i,band i)
    (qMass : |(∑ i,q i)-1|≤η) (eMass : ∑ i,e i≤η)
    (cmp : ∀ i, |band i-A*q i|≤A*e i) :
    (∑ i, |p i-q i|) ≤ 13*η := by
  let S := ∑ i,q i
  let T := ∑ i,band i
  have T1 : T≤1 := (sum_le_sum fun i _ => bLe i).trans_eq hp
  have diff : |T-A*S|≤A*η := by
    dsimp only [T,S]; rw [mul_sum,←sum_sub_distrib]
    exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => cmp i)).trans
      (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left eMass hA)
  change |S-1|≤η at qMass
  have Q := abs_le.mp qMass; have W := abs_le.mp diff
  have small : A≤2 := by
    nlinarith [mul_nonneg hA (show 0≤S-1+η by linarith),mul_nonneg hA (show 0≤1/8-η by linarith)]
  have close : |A-1|≤5*η := by
    have h1 := mul_le_mul_of_nonneg_left Q.1 hA
    have h2 := mul_le_mul_of_nonneg_left Q.2 hA
    change 1-η≤T at bMass
    apply abs_le.mpr; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr small) hη]
  have one (i) : |p i-q i|≤(p i-band i)+A*e i+|A-1| *q i := by
    have E : p i-q i=(p i-band i)+(band i-A*q i)+(A-1)*q i := by ring
    rw [E]; apply (abs_add_le ..).trans
    have HH := abs_add_le (p i-band i) (band i-A*q i)
    rw [abs_of_nonneg (sub_nonneg.mpr (bLe i))] at HH
    rw [abs_mul,abs_of_nonneg (hq i)]; linarith [cmp i]
  apply (sum_le_sum (s:=univ) fun i _ => one i).trans
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hp]
  change 1-T+A*(∑ i,e i)+|A-1| *S≤13*η
  have S0 : 0≤S := sum_nonneg fun i _ => hq i
  have S2 : S≤2 := by linarith
  change 1-η≤T at bMass
  nlinarith [mul_le_mul_of_nonneg_left eMass hA,mul_le_mul_of_nonneg_right small hη,
    mul_le_mul close S2 S0 (by positivity)]
end MoeStraggler
