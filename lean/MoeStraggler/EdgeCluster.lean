module
public import MoeStraggler.FrozenEdge

@[expose] public section
namespace MoeStraggler
open MeasureTheory ProbabilityTheory Filter Topology Set Finset

private def cluster {n : ℕ} (m : ℕ) (l h : ℝ) := {u : Fin n → ℝ |
  ∃ S : Finset (Fin n), S.card=m ∧ (∀ i∈S, l<u i) ∧ ∀ i,u i≤h}

private theorem cluster_prob {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {l h : ℝ} (lh : l≤h) :
    (n.choose m:ℝ)*(μ.real (Ioc l h))^m*(μ.real (Iic l))^(n-m) ≤
    (Measure.pi (fun _ : Fin n => μ)).real (cluster m l h) := by
  classical
  let P := Measure.pi (fun _ : Fin n => μ)
  let T := (univ : Finset (Fin n)).powersetCard m
  let box := fun S : Finset (Fin n) => Set.univ.pi (fun i => if i∈S then Ioc l h else Iic l)
  have mb (S) : MeasurableSet (box S) := MeasurableSet.pi Set.countable_univ (fun i _ => by split <;> measurability)
  have dis : PairwiseDisjoint (T : Set _) box := by
    intro S _ U _ ne; apply Set.disjoint_left.mpr; intro x hs hu
    apply ne; ext i; by_contra h'
    have A := hs i (Set.mem_univ i); have B := hu i (Set.mem_univ i)
    by_cases s : i∈S <;> by_cases u : i∈U <;> simp [s,u] at h' A B <;> grind
  have eqn (S : Finset (Fin n)) (hs : S∈T) : P.real (box S)=(μ.real (Ioc l h))^m*(μ.real (Iic l))^(n-m) := by
    have card := (mem_powersetCard.mp hs).2
    dsimp only [P,box]; rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    have row (i : Fin n) : (μ (if i∈S then Ioc l h else Iic l)).toReal=
        (if i∈S then μ.real (Ioc l h) else μ.real (Iic l)) := by split <;> rfl
    have out : (univ.filter fun j => j∉S)=Sᶜ := by ext; simp
    simp_rw [row]; rw [Finset.prod_ite,out]; simp [card,Finset.card_compl]
  have incl : (⋃ S∈T,box S)⊆cluster m l h := by
    intro x hx; obtain ⟨S,hs⟩ := Set.mem_iUnion.mp hx; obtain ⟨hs,mem⟩ := Set.mem_iUnion.mp hs
    refine ⟨S,(mem_powersetCard.mp hs).2,fun i hi => ?_,fun i => ?_⟩
    · have HH := mem i (Set.mem_univ i); simp only [if_pos hi,Set.mem_Ioc] at HH; exact HH.1
    · have HH := mem i (Set.mem_univ i); by_cases si : i∈S
      · simp only [if_pos si,Set.mem_Ioc] at HH; exact HH.2
      · simp only [if_neg si,Set.mem_Iic] at HH; exact HH.trans lh
  have H := measureReal_mono (μ:=P) incl
  rw [measureReal_biUnion_finset dis (fun S _ => mb S),sum_congr rfl eqn] at H
  simpa [T,card_powersetCard,mul_assoc] using H

/-- For any fixed m there is a nonvanishing probability of m labels within one
    reciprocal extreme scale of the top score. Constants may depend on m. -/
theorem gaussian_edge_cluster (m : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, δ≤(envLaw 1 n).real {u |
      ∃ (t : ℝ) (S : Finset (Fin n)), S.card=m ∧ (∀ i∈S,t<u i) ∧ ∀ i,u i≤t+1/extremeScale n} := by
  let c := Real.sqrt (2*Real.pi)
  have cp : 0<c := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  let A := c/8
  have ap : 0<A := div_pos cp (by norm_num)
  let G := Real.exp (-2)/8
  have gp : 0<G := by dsimp [G]; positivity
  let δ := (G/2)^m/(m.factorial:ℝ)/2
  have fp : (0:ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  filter_upwards [edge_center_scale ap,eventually_gt_atTop (2*m)] with n e hn
  let L := extremeScale n
  let t := edgeCenter A n
  let μ := gaussianReal 0 1
  have lp : 0<L := zero_lt_one.trans_le e.1
  have lo : 3*L/4≤t := e.2.1
  have tp : 0<t := by linarith
  have N : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ratio : (n:ℝ)*stdPDF t/L=1/8 := by
    have h : (n:ℝ)*stdPDF t/L=A/c := e.2.2.2
    rw [h]; dsimp [A]; field_simp
  have band := mul_le_mul_of_nonneg_left (edge_band_lower tp.le e.1 e.2.2.1) N.le
  have small : G≤n*μ.real (Ioc t (t+1/L)) := by
    apply le_trans _ band
    rw [show (n:ℝ)*(stdPDF t*Real.exp (-2)/L)=(n*stdPDF t/L)*Real.exp (-2) by ring,ratio]; dsimp [G]; linarith
  have tail := mul_le_mul_of_nonneg_left (mills_upper tp) N.le
  have Q : n*normalTail 1 t≤1/2 := by
    apply tail.trans; rw [←mul_div_assoc,div_le_iff₀ tp]; have J := (div_eq_iff lp.ne').mp ratio; linarith
  have f : μ.real (Iic t)=1-normalTail 1 t := by rw [normalTail_compl]; ring
  have base : 1/2≤(μ.real (Iic t))^(n-m) := by
    have q1 : normalTail 1 t≤1 := measureReal_le_one
    have J := one_add_mul_le_pow (by linarith : -(2:ℝ)≤ -normalTail 1 t) (n-m)
    have mono := mul_le_mul_of_nonneg_right (show ((n-m:ℕ):ℝ)≤n by exact_mod_cast Nat.sub_le n m) (show 0≤normalTail 1 t from measureReal_nonneg)
    rw [←sub_eq_add_neg,←f] at J; linarith
  have coef := Nat.pow_le_choose (α:=ℝ) m n
  have bound : (n:ℝ)/2≤((n+1-m:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : m≤n+1),Nat.cast_add,Nat.cast_one]; have h : (2:ℝ)*m≤n := by exact_mod_cast (show 2*m≤n by omega)
    linarith
  have bin : ((n:ℝ)/2)^m/(m.factorial:ℝ)≤n.choose m := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound m) fp.le).trans coef
  have low := mul_le_mul (mul_le_mul_of_nonneg_right bin (pow_nonneg (measureReal_nonneg (μ:=μ) (s:=Ioc t (t+1/L))) m)) base (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg measureReal_nonneg _))
  have rate : δ≤((n:ℝ)/2)^m/(m.factorial:ℝ)*(μ.real (Ioc t (t+1/L)))^m*(1/2) := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤G/2 by positivity) (div_le_div_of_nonneg_right small (by norm_num : (0:ℝ)≤2)) m
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h fp.le) (by norm_num : (0:ℝ)≤2)).trans_eq
    rw [div_pow,mul_pow,div_pow]; ring
  apply (rate.trans low).trans
  apply (cluster_prob μ (show t≤t+1/L by linarith [one_div_pos.mpr lp])).trans
  apply measureReal_mono (μ:=envLaw 1 n) _ (measure_ne_top _ _); rintro x ⟨S,card,hot,all⟩; exact ⟨t,S,card,hot,all⟩
end MoeStraggler
