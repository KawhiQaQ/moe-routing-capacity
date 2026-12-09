module
public import MoeStraggler.HallLimit
public import MoeStraggler.FluidLimit
public import MoeStraggler.ReactiveLimit

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology MeasureTheory ProbabilityTheory
variable {n d : ℕ}

def choiceSet (o : Fin d → Fin n) : Finset (Fin n) := univ.image o
def choiceWeight (p : Fin n → ℝ) (o : Fin d → Fin n) := ∏ j, p (o j)

/-- Exact candidate-tuple mass trapped by each cut, including repeated candidates. -/
theorem iid_cut_identity (p : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ o : Fin d → Fin n, if choiceSet o ⊆ s then choiceWeight p o else 0) = (mass p s)^d := by
  classical
  rw [mass,sum_pow']
  rw [←sum_filter]
  congr 1
  ext o; simp [choiceSet,Finset.image_subset_iff,Fintype.mem_piFinset]

theorem cut_optimizer {n d : ℕ} (hn : 0<n) (hd : 0<d) (p : Fin n → ℝ)
    (hp : ∀ i, 0≤p i) (h1 : ∑ i, p i=1) :
    let c := (hallRoot (d:ℝ) p)^(d:ℝ)
    (∀ s : Finset (Fin n), (mass p s)^d≤c*s.card) ∧
    ∃ s : Finset (Fin n), s.Nonempty ∧ (mass p s)^d=c*s.card := by
  classical
  let f := fun s : Finset (Fin n) => mass p s/(s.card:ℝ)^(1/(d:ℝ))
  obtain ⟨s,_,hs⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty f
  change hallRoot (d:ℝ) p=f s at hs
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have full : 0<f univ := by simp [f,mass,h1]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have maxH (v : Finset (Fin n)) : f v ≤ hallRoot (d:ℝ) p := le_sup' f (mem_univ v)
  have rootpos := full.trans_le (maxH univ)
  have hsN : s.Nonempty := by
    by_contra! h; rw [h] at hs; simp [f,mass] at hs; linarith
  let c := (hallRoot (d:ℝ) p)^(d:ℝ)
  have ratio (v : Finset (Fin n)) (hv : v.Nonempty) :
      (f v)^(d:ℝ)=(mass p v)^d/(v.card:ℝ) := by
    have hV : 0<(v.card:ℝ) := Nat.cast_pos.mpr hv.card_pos
    dsimp [f]; rw [Real.div_rpow (mass_nonneg hp _) (Real.rpow_nonneg hV.le _),
      ← Real.rpow_mul hV.le,one_div_mul_cancel hd'.ne',Real.rpow_one,Real.rpow_natCast]
  constructor
  · intro v; by_cases hv : v.Nonempty
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hv.card_pos : (0:ℝ)<v.card)).mp
      rw [←ratio v hv]; exact Real.rpow_le_rpow (div_nonneg (mass_nonneg hp _) (by positivity)) (maxH v) hd'.le
    · simp [not_nonempty_iff_eq_empty.mp hv,mass,hd.ne']
  · refine ⟨s,hsN,?_⟩
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hsN.card_pos.ne' : (s.card:ℝ)≠0)).mp
    rw [←ratio s hsN,hs]

/-- The Hall capacity used in the random-gate exponent theorems is exactly the
    per-batch peak of the actual online least-loaded iid d-choice router in the
    fixed-size fluid limit, with the normalization factor n removed. -/
theorem iid_greedy_hall_limit (hn : 0<n) (hd : 0<d) (p : Fin n → ℝ)
    (hp : ∀ i, 0≤p i) (h1 : ∑ i, p i=1) (g : (Fin n → ℝ) → (Fin d → Fin n) → Fin n)
    (legal : ∀ x o, g x o ∈ choiceSet o) (best : ∀ (x : Fin n → ℝ) o i, i∈choiceSet o → x (g x o)≤x i)
    {ε : ℝ} (he : 0<ε) :
    let c := hallCF (d:ℝ) p/n
    Tendsto (fun B : ℕ => rollout (choiceWeight p) g 0
      (fun y => if ∃ i, (c+ε)*B ≤ y i then 1 else 0) B 0) atTop (𝓝 0) ∧
    Tendsto (fun B : ℕ => rollout (choiceWeight p) g 0
      (fun y => if ∀ i, y i ≤ (c-ε)*B then 1 else 0) B 0) atTop (𝓝 0) := by
  classical
  have prob := iid_cut_identity (d:=d) p univ
  simp [mass,h1] at prob
  obtain ⟨cuts,S,hs,tight⟩ := cut_optimizer hn hd p hp h1
  have non : 0 ≤ (hallRoot (d:ℝ) p)^(d:ℝ) := by
    have h := le_sup' (fun s : Finset (Fin n) => mass p s/(s.card:ℝ)^(1/(d:ℝ))) (mem_univ (∅ : Finset (Fin n)))
    apply Real.rpow_nonneg; change 0≤hallRoot (d:ℝ) p
    simpa only [hallRoot,mass,sum_empty,zero_div] using h
  have H := greedy_fluid_limit (choiceWeight p) (fun o => prod_nonneg fun _ _ => hp _) prob choiceSet g non he legal best
    (fun S => (iid_cut_identity p S).le.trans (cuts S)) S hs ((iid_cut_identity p S).trans tight)
  have eqn : hallCF (d:ℝ) p/n=(hallRoot (d:ℝ) p)^(d:ℝ) := by unfold hallCF; field_simp
  dsimp only; rw [eqn]
  convert H using 2 <;> (funext B; congr 1; funext y; split_ifs <;> rfl)

/-- For the exact pair law used in the reactive counterexample, the proactive
    policy fits capacity gamma/2 per lane with probability tending to one. -/
theorem proactive_iid_separation (g : (Bool → ℝ) → Fin 9 → Bool)
    (letEdges : Fin 9 → Finset Bool := fun i =>
      {(pairedRequests (fun _ => i) 0).1,(pairedRequests (fun _ => i) 0).2})
    (edges_eq : ∀ i, letEdges i = {(pairedRequests (fun _ => i) 0).1,(pairedRequests (fun _ => i) 0).2})
    (legal : ∀ x o, g x o∈letEdges o) (best : ∀ (x : Bool → ℝ) o i, i∈letEdges o → x (g x o)≤x i)
    {γ : ℝ} (hγ : 1<γ) :
    Tendsto (fun B : ℕ => rollout (fun _ : Fin 9 => (1/9:ℝ)) g 0
      (fun y => if ∃ i, (γ/2)*B≤y i then 1 else 0) B 0) atTop (𝓝 0) := by
  classical
  have cuts (S : Finset Bool) : (∑ o : Fin 9, if letEdges o ⊆ S then (1/9:ℝ) else 0) ≤ (1/2:ℝ)*S.card := by
    have cases : S=∅ ∨ S={true} ∨ S={false} ∨ S=univ := by
      by_cases h : true∈S <;> by_cases h' : false∈S
      · right; right; right; ext i; cases i <;> simp [h,h']
      · right; left; ext i; cases i <;> simp [h,h']
      · right; right; left; ext i; cases i <;> simp [h,h']
      · left; ext i; cases i <;> simp [h,h']
    simp only [edges_eq,insert_subset_iff,singleton_subset_iff]
    rcases cases with H|H|H|H <;> subst S <;> norm_num [Fin.sum_univ_succ,pairedRequests]
  have H := greedy_fluid_limit (fun _ : Fin 9 => (1/9:ℝ)) (by norm_num) (by norm_num)
    letEdges g (by norm_num : (0:ℝ)≤1/2) (show 0<(γ-1)/2 by linarith) legal best cuts univ univ_nonempty (by simp only [subset_univ,ite_true,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]; norm_num)
  simpa only [show (1:ℝ)/2+(γ-1)/2=γ/2 by ring] using H.1
end MoeStraggler
