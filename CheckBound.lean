/- Diego Roldan · Nanø Labs Research. Arithmetic comparison for Erdős 616. -/
import PivotDelayed
import Mathlib.Tactic.Linarith
open Nano.Delayed

/- Import checks fix the local radius, quantifiers and bound. -/
example (r : ℕ) (h : 3 ≤ r) :
    FC.Hypergraph.localTransversalBound r (3*r-3) 1 ≤
      (((80000*(r+2)+400000)/400001 : ℕ) : ℕ∞) :=
  erdos_616_linear r h

example {α : Type} [DecidableEq α] (r : ℕ) (hr : 3 ≤ r) (H : Set (Finset α))
    (a : ∀ A ∈ H, A.card=r)
    (b : ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ H, A ⊆ U →
      ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ (80000*(r+2)+400000)/400001 ∧
      ∀ A ∈ H, ∃ z ∈ T, z ∈ A :=
  linear_cover hr a b

/- This file compares the numerical expressions in Theorem 1 of Javi
   López, "Pair intersections and dense cores in the local transversal
   problem" (22 Dec 2026), and the accompanying proof by Nanø Labs Research.
   The comparisons were added after completing the original proof. -/
namespace Nano.Comparison

def lopez (r : ℕ) := (100000*(r+2)+500000)/500001

theorem rounded (r k : ℕ) :
    lopez r ≤ k ↔ 100000*(r+2) ≤ 500001*k := by
  unfold lopez
  omega

theorem compare_bounds (r : ℕ) : linCeil r ≤ lopez r := by
  apply (lin_round r _).mpr
  have := (rounded r _).mp (le_refl (lopez r))
  omega

theorem strict_sequence (k : ℕ) (pos : 1 ≤ k) :
    linCeil (400001*k-2)=80000*k ∧
    80000*k < lopez (400001*k-2) := by
  unfold lopez linCeil
  omega

theorem second_residue (t : ℕ) :
    (linCeil (5*t+2) ≤ t ↔ 320000 ≤ t) ∧ (lopez (5*t+2) ≤ t ↔ 400000 ≤ t) := by
  rw [lin_round,rounded]
  omega

theorem example_rank :
    linCeil 1600002=320000 ∧ lopez 1600002=320001 := by decide

theorem sharpened (j : ℕ) (hj : 1 ≤ j) :
    FC.Hypergraph.localTransversalBound (400001*j-2) (3*(400001*j-2)-3) 1 ≤
      ((80000*j : ℕ) : ℕ∞) ∧ 80000*j < lopez (400001*j-2) := by
  obtain ⟨eq,a⟩ := strict_sequence j hj
  refine ⟨?_,a⟩
  have h := erdos_616_linear (400001*j-2) (by omega)
  change _ ≤ (↑(linCeil (400001*j-2)) : ℕ∞) at h
  rw [eq] at h
  exact h

#print axioms Nano.Delayed.linear_cover
#print axioms Nano.Delayed.erdos_616_linear
#print axioms Nano.Delayed.erdos_616_second_class
#print axioms rounded
#print axioms compare_bounds
#print axioms strict_sequence
#print axioms second_residue
#print axioms sharpened
#print axioms example_rank

end Nano.Comparison
