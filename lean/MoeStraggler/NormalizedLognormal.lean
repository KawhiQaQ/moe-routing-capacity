module
public import MoeStraggler.OptimalSRAMAllocation
public import MoeStraggler.Typical

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory

private theorem exp_mean (s : ℝ) :
    (∫ t : ℝ, Real.exp (s*t) ∂gaussianReal 0 1) = Real.exp (s^2/2) := by
  change mgf id (gaussianReal 0 1) _ = _
  simp [mgf_id_gaussianReal]

theorem logload_moments {ι : Type*} (w σ : ι → ℝ) (i : ι) :
    MemLp (logLoad w σ i) 2 (gaussianReal 0 1) ∧
    (∫ t, logLoad w σ i t ∂gaussianReal 0 1) = w i ∧
    variance (logLoad w σ i) (gaussianReal 0 1) = (w i)^2*(Real.exp ((σ i)^2)-1) := by
  let s := σ i
  let f := logLoad w σ i
  have eqf : f = fun t => (w i*Real.exp (-s^2/2))*Real.exp (s*t) := by
    funext t; dsimp [f,s,logLoad]; rw [mul_assoc,←Real.exp_add]; congr 2; ring
  have eq2 : (f^2) = fun t => ((w i)^2*Real.exp (-s^2))*Real.exp (2*s*t) := by
    funext t; dsimp [f,logLoad,s]; rw [mul_pow,← Real.exp_nat_mul, mul_assoc,← Real.exp_add]
    congr 2; push_cast; ring
  have hi : Integrable (f^2) (gaussianReal 0 1) := eq2 ▸
    (integrable_exp_mul_gaussianReal (2*s)).const_mul _
  have hm : MemLp f 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by rw [eqf]; fun_prop)).mpr hi
  have m : (∫ t, f t ∂gaussianReal 0 1) = w i := by
    rw [eqf,integral_const_mul,exp_mean,mul_assoc,←Real.exp_add]
    rw [show -s^2/2+s^2/2=0 by ring, Real.exp_zero,mul_one]
  refine ⟨hm,m,?_⟩
  change variance f _ = _
  rw [variance_eq_sub hm,eq2,integral_const_mul,exp_mean,m,mul_assoc,←Real.exp_add]
  change _ = (w i)^2*(Real.exp (s^2)-1)
  rw [show -s^2+(2*s)^2/2=s^2 by ring]; ring

noncomputable def totalLoad {n : ℕ} (w σ : Fin n → ℝ) (u : Fin n → ℝ) :=
  ∑ i, logLoad w σ i (u i)

/-- Finite heterogeneous lognormal normalization error under independent Gaussian factors. -/
theorem total_load_squared_error {n : ℕ} (w σ : Fin n → ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    (∫ u, (totalLoad w σ u - n)^2 ∂envLaw 1 n) =
      ∑ i, (w i)^2*(Real.exp ((σ i)^2)-1) := by
  have mem (i : Fin n) := (logload_moments w σ i).1
  have hmem (i : Fin n) := (mem i).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have hm (i : Fin n) : Integrable (fun u : Fin n → ℝ => logLoad w σ i (u i)) (envLaw 1 n) := (hmem i).integrable (by norm_num)
  have eqf : totalLoad w σ = ∑ i : Fin n, (fun u : Fin n → ℝ => logLoad w σ i (u i)) := by ext; simp [totalLoad]
  have mean : ∫ u, totalLoad w σ u ∂envLaw 1 n = n := by
    unfold totalLoad
    rw [integral_finsetSum _ (fun i _ => hm i)]
    have eqn (i : Fin n) : (∫ u : Fin n → ℝ, logLoad w σ i (u i) ∂envLaw 1 n) = w i :=
      (integral_comp_eval (μ:=fun _ : Fin n => gaussianReal 0 1) (mem i).aestronglyMeasurable).trans
        (logload_moments w σ i).2.1
    simpa only [eqn]
  calc _ = variance (totalLoad w σ) (envLaw 1 n) := by
             rw [variance_eq_integral,mean]; unfold totalLoad; exact (memLp_finsetSum univ (fun i _ => hmem i)).aemeasurable
       _ = ∑ i, variance (logLoad w σ i) (gaussianReal 0 1) :=
             eqf ▸ variance_sum_pi (X:=logLoad w σ) mem
       _ = _ := sum_congr rfl fun i _ => (logload_moments w σ i).2.2

/-- Total variation (without the factor 1/2) of the normalized vector and its oracle. -/
theorem normalization_l1 {ι : Type*} [Fintype ι] (D : ι → ℝ) (hD : ∀ i, 0≤D i)
    {N : ℝ} (hN : 0<N) (hT : 0<∑ i, D i) :
    (∑ i, |D i/(∑ j, D j)-D i/N|) = |(∑ i, D i)-N|/N := by
  let T := ∑ i, D i
  have hT0 : T≠0 := hT.ne'
  have h (i : ι) : |D i/T-D i/N| = D i*|T-N|/(T*N) := by
    rw [show D i/T-D i/N = -(D i*(T-N))/(T*N) by field_simp [hT0,hN.ne']; ring,
      abs_div,abs_neg,abs_mul,abs_of_nonneg (hD i),abs_of_pos (mul_pos hT hN)]
  change (∑ i, |D i/T-D i/N|) = _
  simp only [h,←sum_div,←sum_mul]; change T*|T-N|/(T*N) = |T-N|/N
  field_simp [hT0,hN.ne']

/-- Changing the routed mass by L1 distance delta changes the aggregate overload
    by at most delta, simultaneously for every capacity vector. -/
theorem overload_lipschitz {ι : Type*} [Fintype ι] (p q c : ι → ℝ) :
    |(∑ i, max 0 (p i-c i))-(∑ i, max 0 (q i-c i))| ≤ ∑ i, |p i-q i| := by
  rw [←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro i _
  simpa [max_comm,sub_sub_sub_cancel_right] using (abs_max_sub_max_le_abs (p i-c i) (q i-c i) 0)

/-- Quantitative L2 approximation for the true normalized softmax with lognormal
    weights. This statement concerns softmax; Gaussian argmax is a different gate. -/
theorem softmax_lognormal_mse {n : ℕ} (hn : 0<n) (w σ : Fin n → ℝ)
    (hw : ∀ i, 0<w i) (sumw : ∑ i, w i=(n:ℝ)) :
    (∫ u, (∑ i, |logLoad w σ i (u i)/totalLoad w σ u - logLoad w σ i (u i)/n|)^2 ∂envLaw 1 n) =
    (∑ i, (w i)^2*(Real.exp ((σ i)^2)-1))/(n:ℝ)^2 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have eqn (u : Fin n → ℝ) : (∑ i, |logLoad w σ i (u i)/totalLoad w σ u - logLoad w σ i (u i)/n|)^2 =
      ((n:ℝ)^2)⁻¹ * (totalLoad w σ u - n)^2 := by
    have h (i : Fin n) : 0<logLoad w σ i (u i) := mul_pos (hw i) (Real.exp_pos _)
    unfold totalLoad
    rw [normalization_l1 _ (fun i => (h i).le) (by exact_mod_cast hn) (sum_pos (fun i _ => h i) univ_nonempty),
      div_pow,sq_abs,div_eq_inv_mul]
  simp_rw [eqn]; rw [integral_const_mul,total_load_squared_error w σ sumw,div_eq_inv_mul]
end MoeStraggler
