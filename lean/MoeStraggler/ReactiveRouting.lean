module
public import MoeStraggler.FluidLimit

@[expose] public section
namespace MoeStraggler
open Finset Filter Topology ProbabilityTheory MeasureTheory
/-- Each Boolean pair records whether its primary and backup name the hot expert. -/
abbrev Requests := ℕ → Bool × Bool

structure Queues where
  hot : ℕ
  cold : ℕ
  loss : ℕ

def overflowStep (c : ℕ) (r : Bool × Bool) (s : Queues) : Queues :=
  if r.1 then
    if s.hot<c then {s with hot:=s.hot+1}
    else if !r.2 && decide (s.cold<c) then {s with cold:=s.cold+1} else {s with loss:=s.loss+1}
  else
    if s.cold<c then {s with cold:=s.cold+1}
    else if r.2 && decide (s.hot<c) then {s with hot:=s.hot+1} else {s with loss:=s.loss+1}

def overflowRun (c : ℕ) (r : Requests) : ℕ → Queues
  | 0 => ⟨0,0,0⟩
  | t+1 => overflowStep c (r t) (overflowRun c r t)

def prefixCount (v : ℕ → Bool) (n : ℕ) := ∑ j ∈ range n, (if v j then 1 else 0 : ℕ)

private theorem prefix_step (v : ℕ → Bool) (t : ℕ) :
    prefixCount v (t+1)=prefixCount v t + if v t then 1 else 0 := sum_range_succ _ _

private theorem prefix_mono (v : ℕ → Bool) : Monotone (prefixCount v) := by
  apply monotone_nat_of_le_succ; intro n; rw [prefix_step]; omega

private theorem prefix_le (v : ℕ → Bool) (t : ℕ) : prefixCount v t≤t := by
  induction t with
  | zero => simp [prefixCount]
  | succ t ih => rw [prefix_step]; split <;> omega

private theorem run_invariants (c : ℕ) (r : Requests) (t : ℕ) :
    let s := overflowRun c r t
    s.hot≤c ∧ s.cold≤c ∧ s.hot+s.cold+s.loss=t ∧
    (s.hot<c → s.cold ≤ t-prefixCount (fun j => (r j).1) t) := by
  induction t with
  | zero => simp [overflowRun,prefixCount]
  | succ t ih =>
    let s := overflowRun c r t
    let a := prefixCount (fun j => (r j).1) t
    change s.hot≤c ∧ s.cold≤c ∧ s.hot+s.cold+s.loss=t ∧ (s.hot<c → s.cold≤t-a) at ih
    have ha : a≤t := prefix_le _ _
    simp only [overflowRun,prefix_step]
    change (overflowStep c (r t) s).hot≤c ∧ (overflowStep c (r t) s).cold≤c ∧
      (overflowStep c (r t) s).hot+(overflowStep c (r t) s).cold+(overflowStep c (r t) s).loss=t+1 ∧
      ((overflowStep c (r t) s).hot<c → (overflowStep c (r t) s).cold≤t+1-(a+if (r t).1 then 1 else 0))
    rcases H : r t with ⟨u,v⟩; cases u <;> cases v <;>
      simp [overflowStep] <;> split_ifs <;> simp_all <;> omega

private theorem cold_free (c : ℕ) (r : Requests) (N : ℕ) (hC : N≤2*c)
    (hA : N-prefixCount (fun j => (r j).1) N<c) {t : ℕ} (ht : t<N) :
    (overflowRun c r t).cold<c := by
  have h := run_invariants c r t
  have hm : Monotone (fun t => t-prefixCount (fun j => (r j).1) t) := by
    apply monotone_nat_of_le_succ; intro k; rw [prefix_step]; split <;> omega
  have H := hm ht.le
  by_cases hh : (overflowRun c r t).hot<c
  · exact lt_of_le_of_lt (h.2.2.2 hh) (lt_of_le_of_lt H hA)
  · omega

private theorem hot_prefix (c : ℕ) (r : Requests) (N : ℕ) (hC : N≤2*c)
    (hA : N-prefixCount (fun j => (r j).1) N<c) {t : ℕ} (ht : t≤N) :
    (overflowRun c r t).hot = min c (prefixCount (fun j => (r j).1) t) := by
  induction t with
  | zero => simp [overflowRun,prefixCount]
  | succ t ih =>
    have cold := cold_free c r N hC hA (by omega : t<N)
    have eqn := ih (by omega)
    rw [overflowRun,prefix_step]
    rcases H : r t with ⟨u,v⟩; cases u <;> cases v <;>
      simp [overflowStep,cold] <;> first | exact eqn | (split_ifs <;> simp_all <;> omega)

/-- Exact pathwise loss after a hot expert first fills. The cold expert has headroom
    before every arrival under these two verifiable conditions. -/
theorem reactive_path_loss (r : Requests) (N c k : ℕ) (hC : N≤2*c)
    (hA : N-prefixCount (fun j => (r j).1) N<c) (hk : k≤N)
    (hit : c≤prefixCount (fun j => (r j).1) k)
    (before : ∀ t<k, prefixCount (fun j => (r j).1) t<c) :
    (overflowRun c r N).loss =
      prefixCount (fun j => (r j).1 && (r j).2) N - prefixCount (fun j => (r j).1 && (r j).2) k := by
  let A := fun t => prefixCount (fun j => (r j).1) t
  let D := fun t => prefixCount (fun j => (r j).1 && (r j).2) t
  have all (t : ℕ) (ht : t≤N) :
      (overflowRun c r t).loss + D (min t k) = D t := by
    induction t with
    | zero => simp [overflowRun]
    | succ t ih =>
      have I := ih (by omega)
      have hot := hot_prefix c r N hC hA (by omega : t≤N)
      have cold := cold_free c r N hC hA (by omega : t<N)
      by_cases H : t<k
      · have room : (overflowRun c r t).hot<c := by rw [hot]; exact (min_le_right _ _).trans_lt (before _ H)
        rw [min_eq_left (by omega : t≤k)] at I
        rw [min_eq_left (by omega : t+1≤k),overflowRun]
        rcases E : r t with ⟨u,v⟩; cases u <;> cases v <;> simp [overflowStep,room,cold] <;> omega
      · have full : (overflowRun c r t).hot=c := by
          rw [hot,min_eq_left (hit.trans (prefix_mono _ (by omega : k≤t)))]
        rw [min_eq_right (by omega : k≤t)] at I
        rw [min_eq_right (by omega : k≤t+1),overflowRun]
        change (overflowStep c (r t) _).loss+D k=prefixCount _ (t+1)
        rw [prefix_step]; change _=D t+_
        rcases E : r t with ⟨u,v⟩; cases u <;> cases v <;> simp [overflowStep,full,cold] <;> omega
  have H := all N le_rfl; rw [min_eq_right hk] at H
  change _=D N-D k; omega

end MoeStraggler
