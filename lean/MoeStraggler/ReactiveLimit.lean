module
public import MoeStraggler.ReactiveRouting

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology ProbabilityTheory MeasureTheory

/-- Exact fluid loss for the reactive router, allowing arbitrary streams obeying
    the two frequency limits. Capacity is floored to a whole number of tokens. -/
theorem reactive_fluid_loss (r : Requests) {α p q : ℝ} (ha : 1/2<α) (hap : α<p)
    (hcold : 1-p<α)
    (Ap : Tendsto (fun n : ℕ => (prefixCount (fun j => (r j).1) n:ℝ)/n) atTop (𝓝 p))
    (Dq : Tendsto (fun n : ℕ => (prefixCount (fun j => (r j).1 && (r j).2) n:ℝ)/n) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => ((overflowRun ⌊α*n⌋₊ r n).loss:ℝ)/n) atTop (𝓝 (q*(1-α/p))) := by
  classical
  let A := fun n => prefixCount (fun j => (r j).1) n
  let D := fun n => prefixCount (fun j => (r j).1 && (r j).2) n
  let C := fun n : ℕ => ⌊α*n⌋₊
  have hα : 0<α := by linarith
  have hp := hα.trans hap
  have ctop : Tendsto C atTop atTop := tendsto_nat_floor_mul_atTop α hα
  have hC := (tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hit : ∀ᶠ n : ℕ in atTop, C n≤A n := by
    filter_upwards [hC.eventually_lt Ap hap,eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp (show (C n:ℝ)/n < (A n:ℝ)/n from h)).le
  have existsHit (n : ℕ) : ∃ t, C n≤A t := by
    have grow : Tendsto (fun n : ℕ => (A n:ℝ)) atTop atTop := by
      have H := Filter.Tendsto.pos_mul_atTop hp Ap (tendsto_natCast_atTop_atTop (R:=ℝ))
      apply H.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
      change (A n:ℝ)/n*n=(A n:ℝ); field_simp
    obtain ⟨t,ht⟩ := (grow.eventually_ge_atTop (C n:ℝ)).exists
    exact ⟨t,by exact_mod_cast ht⟩
  let k := fun n => Nat.find (existsHit n)
  have first (n : ℕ) : C n≤A (k n) ∧ ∀ t<k n, A t<C n :=
    ⟨Nat.find_spec (existsHit n), fun _ h => Nat.lt_of_not_ge (Nat.find_min (existsHit n) h)⟩
  have exactHit (n : ℕ) : A (k n)=C n := by
    have H := first n
    cases hk : k n with
    | zero => have := H.1; rw [hk] at this; simpa [A,prefixCount,hk] using (this.antisymm (Nat.zero_le _)).symm
    | succ t =>
      have before := H.2 t (by omega)
      have step : A (t+1) = A t + if (r t).1 then 1 else 0 := sum_range_succ _ _
      have lo := H.1; rw [hk] at lo
      split_ifs at step <;> omega
  have ktop : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono _ ctop; intro n
    calc C n ≤ A (k n) := (first n).1
         _ ≤ k n := by
           dsimp [A,prefixCount]
           calc _ ≤ ∑ _j ∈ range (k n), (1:ℕ) := sum_le_sum fun j _ => by split_ifs <;> decide
                _ = _ := by simp
  have krate : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 (α/p)) := by
    apply (hC.div (Ap.comp ktop) hp.ne').congr'
    filter_upwards [ktop.eventually_gt_atTop 0,ctop.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hk hc hn
    change (C n:ℝ)/n / ((A (k n):ℝ)/k n) = (k n:ℝ)/n
    rw [exactHit]; field_simp
  have joint := (Dq.comp ktop).mul krate
  have dlim : Tendsto (fun n : ℕ => (D (k n):ℝ)/n) atTop (𝓝 (q*(α/p))) := by
    apply joint.congr'; filter_upwards [ktop.eventually_gt_atTop 0] with n hk
    change (D (k n):ℝ)/k n*((k n:ℝ)/n)=(D (k n):ℝ)/n; field_simp
  rw [show q*(1-α/p)=q-q*(α/p) by ring]
  apply (Dq.sub dlim).congr'
  filter_upwards [hit,hC.eventually (lt_mem_nhds ha),
    ((tendsto_const_nhds (x:=(1:ℝ))).sub Ap).eventually_lt hC hcold,
    eventually_gt_atTop 0] with n hfit hcap hother hn
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have H := (lt_div_iff₀ hn').mp (show (1:ℝ)/2 < (C n:ℝ)/n from hcap)
  have H' := (lt_div_iff₀ hn').mp (show ((n:ℝ)-A n)/n < (C n:ℝ)/n from by
    rw [sub_div,div_self hn'.ne']; exact hother)
  rw [div_mul_cancel₀ _ hn'.ne'] at H'
  have cap : n≤2*C n := by exact_mod_cast (show (n:ℝ)≤2*C n by linarith)
  have other : n-A n<C n := by
    have H'' : (n:ℝ)<(C n:ℝ)+A n := by linarith
    have Hn : n<C n+A n := by exact_mod_cast H''
    have posC : 0<C n := by omega
    omega
  have hk : k n ≤ n := Nat.find_min' _ hfit
  have path := reactive_path_loss r n (C n) (k n) cap other hk (first n).1 (first n).2
  have monot : Monotone D := by
    apply monotone_nat_of_le_succ; intro t
    change prefixCount _ t ≤ prefixCount _ (t+1)
    unfold prefixCount; rw [sum_range_succ]; omega
  change (D n:ℝ)/n-(D (k n):ℝ)/n=((overflowRun (C n) r n).loss:ℝ)/n
  rw [path,Nat.cast_sub (monot hk),sub_div]

private theorem iid_count {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] (v : ι → Bool) :
    ∀ᵐ ω : ℕ → ι ∂Measure.infinitePi (fun _ => μ), Tendsto
      (fun n : ℕ => (prefixCount (fun j => v (ω j)) n:ℝ)/n) atTop
      (𝓝 (∫ i, (if v i then 1 else 0 : ℝ) ∂μ)) := by
  let f := fun i => if v i then (1:ℝ) else 0
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X := fun j (ω : ℕ → ι) => f (ω j)
  have mf : Measurable f := Measurable.of_discrete
  have ev (j : ℕ) := (measurePreserving_eval_infinitePi (fun _ => μ) j).hasLaw
  have idd (i : ℕ) : IdentDistrib (X i) (X 0) P P := ((ev i).identDistrib (ev 0)).comp mf
  have ind := iIndepFun_infinitePi (P:=fun _ : ℕ => μ) (X:=fun _ => f) (fun _ => mf)
  have hint : Integrable (X 0) P := (ev 0).integrable_comp (Integrable.of_finite (f:=f) (μ:=μ))
  have H := strong_law_ae_real X hint (fun _ _ h => ind.indepFun h) idd
  have mean : (∫ ω, X 0 ω ∂P) = ∫ i, f i ∂μ := (ev 0).integral_comp mf.aestronglyMeasurable
  rw [mean] at H; filter_upwards [H] with ω h
  apply h.congr'; filter_upwards with n
  simp [prefixCount,X,f,Nat.cast_sum]

/-- Concrete iid pair law: primary hot probability 2/3 and double-hot probability 4/9,
    exactly as from two independent categorical choices with replacement. -/
noncomputable def nineDie : PMF (Fin 9) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1/9:ℝ)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (by intros; norm_num)]; norm_num)

def pairedRequests (ω : ℕ → Fin 9) : Requests := fun j =>
  (decide ((ω j).val<6),decide ((ω j).val<4 ∨ (6≤(ω j).val ∧ (ω j).val<8)))

theorem reactive_iid_separation {γ : ℝ} (hg : 1<γ) (hγ : γ<4/3) :
    ∀ᵐ ω : ℕ → Fin 9 ∂Measure.infinitePi (fun _ => nineDie.toMeasure),
    Tendsto (fun n : ℕ => ((overflowRun ⌊(γ/2)*n⌋₊ (pairedRequests ω) n).loss:ℝ)/n)
      atTop (𝓝 ((4/9)*(1-3*γ/4))) := by
  let f := fun i : Fin 9 => decide (i.val<6)
  let g := fun i : Fin 9 => f i && decide (i.val<4 ∨ (6 ≤ i.val ∧ i.val<8))
  have m1 : (∫ i, (if f i then 1 else 0 : ℝ) ∂nineDie.toMeasure)=2/3 := by
    rw [PMF.integral_eq_sum]; norm_num [nineDie,Fin.sum_univ_succ,f]
  have m2 : (∫ i, (if g i then 1 else 0 : ℝ) ∂nineDie.toMeasure)=4/9 := by
    rw [PMF.integral_eq_sum]; norm_num [nineDie,Fin.sum_univ_succ,g,f]
  have A := iid_count nineDie.toMeasure f
  have D := iid_count nineDie.toMeasure g
  rw [m1] at A; rw [m2] at D
  filter_upwards [A,D] with ω hA hD
  have H := reactive_fluid_loss (pairedRequests ω) (α:=γ/2) (p:=2/3) (q:=4/9)
    (by linarith) (by linarith) (by linarith) hA hD
  convert H using 2; ring
end MoeStraggler
