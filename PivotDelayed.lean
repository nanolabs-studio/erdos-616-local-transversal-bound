/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Delayed selection and a common incidence estimate on the local transversal number (Erdős 616)
Version 1.0. Diego Roldan · Nanø Labs Research.
Proof and formalization developed with OpenAI Codex. 22 December 2026.

Given a family of r-sets (r ≥ 3), suppose each nonempty subfamily with
union of size at most 3r−3 has a common point. There is a transversal with
at most ceil(80000 (r+2) / 400001) points. This is a partial result.
An exchange mask is chosen after seeing the last test. A single
three-block estimate applies to three of the four final edges.
The exact optimum remains open in general.

Read Nano.Delayed.linear_cover for the direct set statement, and
Nano.Delayed.erdos_616_linear for the finite extremal quantity.
Their proofs do not use a conjectured value for the optimum.

This development builds on the method of Cinna Davis and collaborators,
including their three lists, comparison of rows, and exchange framework.
See https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/
and commit d48bc0af9ccec339e9987e19b061043e41d4bda3 in
https://github.com/1337isnot1337/solved-conjectures (LINEAR-ERRORS.md and
SPLIT-SYMMETRY.md). Earlier work by Erdős, Hajnal and Tuza, JCTA 1991,
doi:10.1016/0097-3165(91)90074-Q. No priority claim or external review.

The Apache 2.0 notice above applies to the four adapted catalogue definitions
in Nano.Delayed.FC. See the attribution with those definitions.
-/

namespace Nano.DelayedCounts
open Finset
variable {α ι : Type} [DecidableEq α] {I : Finset ι}
    {X Y : ι → Finset α} {U T : Finset α}

public def freq (I : Finset ι) (X : ι → Finset α) (z : α) : ℕ :=
  (I.filter fun i => z ∈ X i).card

public theorem freq_sum (I : Finset ι) (X : ι → Finset α) (z : α) :
    freq I X z = ∑ i ∈ I, (if z ∈ X i then 1 else 0 : ℕ) := by
  rw [← sum_filter]
  simp [freq]

public theorem freq_le (I : Finset ι) (X : ι → Finset α) (z : α) :
    freq I X z ≤ I.card := card_filter_le _ _

public theorem count_inter (A B : Finset α) :
    (A ∩ B).card = ∑ z ∈ A, (if z ∈ B then 1 else 0 : ℕ) := by
  rw [← sum_filter, show A.filter (· ∈ B) = A ∩ B by ext; simp]
  simp

public theorem count_points (I : Finset ι) (X : ι → Finset α) (U : Finset α) :
    ∑ i ∈ I, (U ∩ X i).card = ∑ z ∈ U, freq I X z := by
  simp_rw [freq_sum, count_inter]
  exact sum_comm

#print axioms freq_sum
#print axioms freq_le
#print axioms count_inter
#print axioms count_points

end Nano.DelayedCounts

namespace Nano.Delayed
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem union_three (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have p := card_union_add_card_inter A B
  have q := card_union_add_card_inter (A ∪ B) C
  have r := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have he : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext z
    simp only [mem_inter]
    tauto
  rw [he,← union_inter_distrib_right] at r
  omega

public theorem card_avoids (sub : U ⊆ A) (miss : Disjoint U B) :
    (A ∩ B).card + U.card ≤ A.card := by
  have lim : A ∩ B ∪ U ⊆ A := union_subset inter_subset_left sub
  have no : Disjoint (A ∩ B) U := Disjoint.mono_left inter_subset_right miss.symm
  rw [← card_union_of_disjoint no]
  exact card_le_card lim

public theorem count_cut (A B C : Finset α) :
    (C \ (A ∪ B)).card + (A ∩ C).card + (B ∩ C).card =
      C.card + (A ∩ B ∩ C).card := by
  have t := union_three A B C
  have l := card_sdiff_add_card_inter C (A ∪ B)
  rw [inter_comm C (A ∪ B)] at l
  have := card_union_add_card_inter (A ∪ B) C
  have := card_union_add_card_inter A B
  omega

#print axioms union_three
#print axioms card_avoids
#print axioms count_cut

end Nano.Delayed

/-! ## 1. Minimal intersections and the repeated-incidence budget -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public def LRule (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ F, A ⊆ U →
    ∃ x ∈ A, ∀ B ∈ F, B ⊆ U → x ∈ B

public structure LStart (t r : ℕ) (F : Finset (Finset α)) : Prop where
  pos : 1 ≤ t
  large : 3 ≤ r
  close : 2*r ≤ 11*t+1
  size : ∀ A ∈ F, A.card = r
  rule : LRule r F
  free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A

public structure LBase (t r z : ℕ) (F : Finset (Finset α))  : Prop extends LStart t r F where
  room : 80000*z ≤ t
  shift : r+2 = 5*t+z
  positive : 3 ≤ z

public theorem LStart.pair (s : LStart t r F) (ha : A ∈ F) (hb : B ∈ F) :
    1 ≤ (A ∩ B).card := by
  have := s.large
  have sm : (A ∪ B).card ≤ (3*r-3) := by
    have := card_union_le A B
    rw [s.size A ha,s.size B hb] at this
    omega
  obtain ⟨z,za,hz⟩ := s.rule (A ∪ B) sm A ha subset_union_left
  exact card_pos.mpr ⟨z,mem_inter.mpr ⟨za,hz B hb subset_union_right⟩⟩

public theorem LStart.triple (s : LStart t r F) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) :
    1 ≤ (A ∩ B ∩ C).card := by
  by_contra fail
  have := s.large
  have t' := union_three A B C
  rw [s.size A ha,s.size B hb,s.size C hc] at t'
  have := s.pair ha hb
  have := s.pair ha hc
  have := s.pair hb hc
  obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ C) (by omega) A ha
    (Subset.trans subset_union_left subset_union_left)
  have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
  have zc := hz C hc subset_union_right
  exact fail (card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,zc⟩⟩)

public theorem LStart.low (s : LStart t r F) (ha : A ∈ F) (hb : B ∈ F) :
    (t+1) ≤ (A ∩ B).card := by
  by_contra fail
  obtain ⟨C,hc,d⟩ := s.free (A ∩ B) (by omega)
  have hi := s.triple ha hb hc
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at hi
  omega

public theorem LStart.shadow (s : LStart t r F) {m : ℕ} (hm : (A ∩ B).card = m)
    (hc : C ∈ F) (ac : m ≤ (A ∩ C).card) (bc : m ≤ (B ∩ C).card)
    (sub : U ⊆ A ∩ B) (hu : U.card=t) (avoid : Disjoint U C) :
    (C \ (A ∪ B)).card + m + t ≤ r := by
  have small := card_avoids sub avoid
  rw [hm,hu] at small
  have p := union_three A B C
  have q := card_union_add_card_inter A B
  have r' := card_union_add_card_inter (A ∪ B) C
  have t' := card_sdiff_add_card_inter C (A ∪ B)
  rw [inter_comm C (A ∪ B),s.size C hc] at t'
  omega

public theorem LStart.minimum (s : LStart t r F) :
    ∃ A ∈ F, ∃ B ∈ F, ∀ R ∈ F, ∀ G ∈ F, (A ∩ B).card ≤ (R ∩ G).card := by
  obtain ⟨C,hc,_⟩ := s.free ∅ (by simp)
  have p : (F ×ˢ F).Nonempty := ⟨(C,C),mem_product.mpr ⟨hc,hc⟩⟩
  obtain ⟨⟨A,B⟩,q,r⟩ := exists_min_image (F ×ˢ F)
    (fun t => (t.1 ∩ t.2).card) p
  exact ⟨A,(mem_product.mp q).1,B,(mem_product.mp q).2,
    fun R hr G hg => r (R,G) (mem_product.mpr ⟨hr,hg⟩)⟩

public theorem LStart.shrink (s : LStart t r F) (ha : A ∈ F) (hb : B ∈ F)
    {m : ℕ} (hm : (A ∩ B).card=m)
    (least : ∀ R ∈ F, ∀ G ∈ F, m ≤ (R ∩ G).card)
    (q : ℕ) (sub : U ⊆ A ∩ B) (size : U.card ≤ t*q) :
    ∃ V : Finset α, V.card ≤ q * ((r-t)-m) ∧
      ∀ z ∈ U, ∃ R ∈ F, R ⊆ A ∪ B ∪ V ∧ z ∉ R := by
  induction q generalizing U with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro z hz
    rw [Nat.mul_zero] at size
    have := card_pos.mpr ⟨z,hz⟩
    omega
  | succ q ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (min_le_right t U.card)
    have low := s.low ha hb
    obtain ⟨Z,tz,zs,zc⟩ := exists_subsuperset_card_eq (Subset.trans ts sub)
      (show T.card ≤ t by omega) (by omega)
    obtain ⟨C,hc,d⟩ := s.free Z zc.le
    have lim := s.shadow hm hc (least A ha C hc) (least B hb C hc) zs zc d
    have e : (U \ T).card ≤ t*q := by
      rw [card_sdiff_of_subset ts]
      omega
    obtain ⟨V,vc,w⟩ := ih (Subset.trans sdiff_subset sub) e
    refine ⟨V ∪ (C \ (A ∪ B)),?_,?_⟩
    · have h := card_union_le V (C \ (A ∪ B))
      rw [Nat.succ_mul]
      omega
    intro z hz
    by_cases h : z ∈ T
    · refine ⟨C,hc,?_,fun a => disjoint_left.mp d (tz h) a⟩
      intro y hy
      by_cases inside : y ∈ A ∪ B
      · exact mem_union_left _ inside
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,inside⟩))
    obtain ⟨R,hr,sr,no⟩ := w z (mem_sdiff.mpr ⟨hz,h⟩)
    exact ⟨R,hr,Subset.trans sr (union_subset_union (fun _ hw => hw) subset_union_left),no⟩

public theorem LStart.least (s : LStart t r F) :
    ∃ A ∈ F, ∃ B ∈ F, (2*t + 3*(A ∩ B).card ≤ r+2) ∧
      ∀ R ∈ F, ∀ G ∈ F, (A ∩ B).card ≤ (R ∩ G).card := by
  obtain ⟨A,ha,B,hb,least⟩ := s.minimum
  let m := (A ∩ B).card
  have := s.large
  have := s.close
  have := s.pos
  have lt := s.low ha ha
  rw [inter_self,s.size A ha] at lt
  have sm : m ≤ (r-t) := by
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show t ≤ A.card by rw [s.size A ha]; omega)
    obtain ⟨R,hr,d⟩ := s.free S hc.le
    have t' := card_avoids hs d
    have l := least A ha R hr
    rw [s.size A ha,hc] at t'
    change (A ∩ B).card ≤ (r-t)
    omega
  have need : ∀ q : ℕ, m ≤ t*q → (3*r-2) + m ≤ (2*r) + q*((r-t)-m) := by
    intro q slots
    obtain ⟨V,hv,cover⟩ := s.shrink ha hb (show (A ∩ B).card=m from rfl)
      least q (fun _ hu => hu) slots
    have large : (3*r-2) ≤ (A ∪ B ∪ V).card := by
      by_contra fail
      obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ V) (by omega) A ha
        (Subset.trans subset_union_left subset_union_left)
      have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
      obtain ⟨R,hr,sr,out⟩ := cover z (mem_inter.mpr ⟨za,zb⟩)
      exact out (hz R hr sr)
    have t' := card_union_add_card_inter A B
    rw [s.size A ha,s.size B hb] at t'
    have l := card_union_le (A ∪ B) V
    change (A ∪ B).card + m = _ at t'
    omega
  have low : (t+1) ≤ m := s.low ha hb
  refine ⟨A,ha,B,hb,?_,least⟩
  change 2*t+3*m ≤ r+2
  have h₂ := need 2
  have h₃ := need 3
  have h₄ := need 4
  have h₅ := need 5
  have := s.large
  have := s.close
  omega

#print axioms LStart.pair
#print axioms LStart.triple
#print axioms LStart.low
#print axioms LStart.shadow
#print axioms LStart.minimum
#print axioms LStart.shrink
#print axioms LStart.least

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem LBase.four (s : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (none : Disjoint (A ∩ B ∩ C) D) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card + (A ∩ D).card +
      (B ∩ D).card + ((C ∩ D) \ (A ∪ B)).card ≤
        (5*t+z) + (A ∩ B ∩ C).card + (A ∩ B ∩ D).card := by
  have := s.large
  have := s.shift
  let V := (C \ (A ∪ B)) ∪ (D \ (A ∪ B))
  have large : (3*r-2) ≤ (A ∪ B ∪ V).card := by
    by_contra fail
    obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ V) (by omega) A ha
      (Subset.trans subset_union_left subset_union_left)
    have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
    have zc : z ∈ C := by
      apply hz C hc
      intro y hy
      by_cases yes : y ∈ A ∪ B
      · exact mem_union_left _ yes
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,yes⟩))
    have zd : z ∈ D := by
      apply hz D hd
      intro y hy
      by_cases yes : y ∈ A ∪ B
      · exact mem_union_left _ yes
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,yes⟩))
    exact disjoint_left.mp none (mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,zc⟩) zd
  have eq : (C \ (A ∪ B)) ∩ (D \ (A ∪ B)) = (C ∩ D) \ (A ∪ B) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  have t' := card_union_add_card_inter (C \ (A ∪ B)) (D \ (A ∪ B))
  rw [eq] at t'
  change V.card + _ = _ at t'
  have x := count_cut A B C
  have y := count_cut A B D
  have w := card_union_add_card_inter A B
  rw [s.size A ha,s.size B hb] at w
  rw [s.size C hc] at x
  rw [s.size D hd] at y
  have := card_union_le (A ∪ B) V
  omega

public theorem LBase.tri (p : LBase t r z F) (ha : A ∈ F) (hb : B ∈ F)
    (hc : C ∈ F) (sm : (A ∩ B ∩ C).card ≤ t)
    (least : ∀ G ∈ F, ∀ H ∈ F, t+s ≤ (G ∩ H).card) :
    (A ∩ C).card + (B ∩ C).card + 2*s ≤ (2*t+z) + (A ∩ B ∩ C).card := by
  obtain ⟨U,sub,inside,sz⟩ := exists_subsuperset_card_eq
    (show A ∩ B ∩ C ⊆ A ∩ B from inter_subset_left) sm
    (show t ≤ (A ∩ B).card from le_trans (by omega : t ≤ (t+1)) (p.low ha hb))
  obtain ⟨D,hd,d⟩ := p.free U sz.le
  have q := p.four ha hb hc hd (Disjoint.mono_left sub d)
  have x := card_avoids inside d
  rw [sz] at x
  have := least A ha D hd
  have := least B hb D hd
  omega

public theorem LBase.budget (p : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (none : Disjoint (A ∩ B ∩ C) D) :
    3*r-2 ≤ (A ∪ B ∪ C ∪ D).card := by
  by_contra ng
  obtain ⟨x,xa,e⟩ := p.rule (A ∪ B ∪ C ∪ D) (by omega) A ha
    (Subset.trans (Subset.trans subset_union_left subset_union_left) subset_union_left)
  have xb := e B hb (Subset.trans (Subset.trans subset_union_right subset_union_left) subset_union_left)
  have xc := e C hc (Subset.trans subset_union_right subset_union_left)
  exact disjoint_left.mp none (mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩) (e D hd subset_union_right)

public theorem LBase.add_last (p : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (none : Disjoint (A ∩ B ∩ C) D) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card + (D ∩ (A ∪ B ∪ C)).card ≤
        5*t+z+(A ∩ B ∩ C).card := by
  have := p.budget ha hb hc hd none
  have := p.shift
  have e := union_three A B C
  rw [p.size A ha,p.size B hb,p.size C hc] at e
  have q := card_union_add_card_inter (A ∪ B ∪ C) D
  rw [inter_comm _ D,p.size D hd] at q
  omega

public theorem LBase.trace (p : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (sm : (A ∩ B ∩ C).card ≤ t) :
    (A ∩ (B ∪ C)).card ≤ 2*t+z := by
  have l : ∀ G ∈ F, ∀ H ∈ F, t+1 ≤ (G ∩ H).card := fun _ g _ h => p.low g h
  have e : B ∩ C ∩ A = A ∩ B ∩ C := by rw [inter_comm _ A,←inter_assoc]
  have h := p.tri hb hc ha (by rw [e];exact sm) l
  have q : A ∩ B ∩ (A ∩ C) = A ∩ B ∩ C := by ext x;simp only [mem_inter];tauto
  have o := card_union_add_card_inter (A ∩ B) (A ∩ C)
  rw [inter_comm B A,inter_comm C A,e] at h
  rw [←inter_union_distrib_left,q] at o
  omega

public theorem LBase.gap (p : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (sm : (A ∩ B ∩ C).card ≤ t) :
    ((A ∩ B) \ C).card ≤ t+z := by
  have h : ((A ∩ B) \ C) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C) := by
    intro x g
    simp only [mem_union,mem_inter,mem_sdiff] at g ⊢
    tauto
  have d : Disjoint ((A ∩ B) \ C) (A ∩ C) :=
    disjoint_left.mpr fun _ l q => (mem_sdiff.mp l).2 (mem_inter.mp q).2
  have e := card_le_card h
  rw [card_union_of_disjoint d] at e
  have := p.low ha hc
  have := p.trace ha hb hc sm
  omega

public theorem LStart.normalize (p : LStart t r F) (small : 80000*(r+2) ≤ 400001*t) :
    ∃ z, LBase t r z F := by
  obtain ⟨A,ha,B,hb,bd,_⟩ := p.least
  have := p.low ha hb
  exact ⟨r+2-5*t,p,by omega,by omega,by omega⟩

#print axioms LBase.four
#print axioms LBase.tri
#print axioms LBase.budget
#print axioms LBase.add_last
#print axioms LBase.trace
#print axioms LBase.gap
#print axioms LStart.normalize

end Nano.Delayed

/-! ## 2. Finite lists, regions and weighted incidence counts -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/-!
A list is stored as a finite set of edges. Distinct slots give
distinct edges since every edge hits the distinguished pair.
-/
variable {T T' : Finset (Finset α)}
public structure LTriple (t : ℕ) (F : Finset (Finset α)) (A B C : Finset α)
    (a b d q : ℕ) : Prop where
  ha : A ∈ F
  hb : B ∈ F
  hc : C ∈ F
  bc : (B ∩ C).card = t+a
  ac : (A ∩ C).card = t+b
  ab : (A ∩ B).card = t+d
  triple : (A ∩ B ∩ C).card = q

public theorem LTriple.swap (g : LTriple t F A B C a b d q) :
    LTriple t F B A C b a d q :=
  ⟨g.hb,g.ha,g.hc,g.ac,g.bc,by rw [inter_comm,g.ab],by rw [inter_comm B A,g.triple]⟩

public theorem LTriple.turn (g : LTriple t F A B C a b d q) :
    LTriple t F A C B a d b q :=
  ⟨g.ha,g.hc,g.hb,by rw [inter_comm,g.bc],g.ab,g.ac,
    by rw [inter_assoc,inter_comm C B,←inter_assoc,g.triple]⟩

public structure LDeck (F : Finset (Finset α)) (A B C : Finset α) (a n : ℕ)
    (T : Finset (Finset α)) : Prop where
  count : T.card = n
  sub : T ⊆ F
  avoids : ∀ D ∈ T, Disjoint (A ∩ B ∩ C) D
  cut : ∀ D ∈ T, (B ∩ C ∩ D).card ≤ a
  separate : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint (B ∩ C ∩ D) E

public theorem LDeck.turn (l : LDeck F A B C a n T) : LDeck F A C B a n T :=
  ⟨l.count,l.sub,by rw [inter_assoc A C,inter_comm C B,←inter_assoc];exact l.avoids,
    by rw [inter_comm C B];exact l.cut,by rw [inter_comm C B];exact l.separate⟩

public theorem LBase.slots (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (n : ℕ) (su : U ⊆ (B ∩ C) \ A) (sz : n*a ≤ U.card) :
    ∃ T, LDeck F A B C a n T ∧ ∀ D ∈ T, B ∩ C ∩ D ⊆ U := by
  induction n generalizing U with
  | zero =>
    exact ⟨∅,⟨by simp,empty_subset _,by simp,by simp,by simp⟩,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at sz
    obtain ⟨K,ku,kc⟩ := exists_subset_card_eq (show a ≤ U.card by omega)
    have kb : K ⊆ B ∩ C := Subset.trans ku (Subset.trans su sdiff_subset)
    obtain ⟨D,hd,no⟩ := p.free ((B ∩ C) \ K) (by
      rw [card_sdiff_of_subset kb,g.bc,kc];omega)
    have inK : B ∩ C ∩ D ⊆ K := by
      intro x hx
      obtain ⟨hbc,hD⟩ := mem_inter.mp hx
      by_contra ng
      exact disjoint_left.mp no (mem_sdiff.mpr ⟨hbc,ng⟩) hD
    have nd : Disjoint (A ∩ B ∩ C) D := by
      apply disjoint_left.mpr
      intro x h xd
      obtain ⟨ab,c⟩ := mem_inter.mp h
      have g := inK (mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ab).2,c⟩,xd⟩)
      exact (mem_sdiff.mp (su (ku g))).2 (mem_inter.mp ab).1
    obtain ⟨T,l,w⟩ := ih (Subset.trans (show U \ K ⊆ U from sdiff_subset) su)
      (by rw [card_sdiff_of_subset ku];omega)
    have sep : ∀ E ∈ T, Disjoint (B ∩ C ∩ D) E := by
      intro E h
      apply disjoint_left.mpr
      intro x q xe
      exact (mem_sdiff.mp (w E h (mem_inter.mpr ⟨(mem_inter.mp q).1,xe⟩))).2 (inK q)
    have miss : D ∉ T := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (p.triple g.hb g.hc hd)
      exact disjoint_left.mp (sep D h) hx (mem_inter.mp hx).2
    refine ⟨insert D T,⟨by rw [card_insert_of_notMem miss,l.count],
        insert_subset hd l.sub,?_,?_,?_⟩,?_⟩
    · intro E e
      rcases mem_insert.mp e with rfl|e
      · exact nd
      exact l.avoids _ e
    · intro E e
      rcases mem_insert.mp e with rfl|e
      · exact (card_le_card inK).trans kc.le
      exact l.cut _ e
    · intro E e G h ne
      rcases mem_insert.mp e with eq|e
      · subst E
        exact sep _ ((mem_insert.mp h).resolve_left (Ne.symm ne))
      rcases mem_insert.mp h with eq|h
      · subst G
        apply disjoint_left.mpr
        intro x u xd
        exact disjoint_left.mp (sep E e) (mem_inter.mpr ⟨(mem_inter.mp u).1,xd⟩)
          (mem_inter.mp u).2
      exact l.separate E e G h ne
    · intro E e
      rcases mem_insert.mp e with rfl|e
      · exact Subset.trans inK ku
      exact Subset.trans (w E e) sdiff_subset

public theorem LBase.deck (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (qa : q ≤ 2*u) (aa : a ≤ u) (sz : (n+1)*u ≤ t) :
    ∃ T, LDeck F A B C a n T := by
  have room : n*a ≤ ((B ∩ C) \ A).card := by
    have h := card_sdiff_add_card_inter (B ∩ C) A
    rw [inter_comm _ A,←inter_assoc,g.triple,g.bc] at h
    rw [Nat.succ_mul] at sz
    by_cases hn : n=0
    · simp [hn]
    have hn' := Nat.mul_le_mul_left (n-1) aa
    have rn : (n-1)*a+a=n*a := by rw [←Nat.succ_mul,show (n-1).succ=n by omega]
    have ru : (n-1)*u+u=n*u := by rw [←Nat.succ_mul,show (n-1).succ=n by omega]
    omega
  obtain ⟨T,w,_⟩ := p.slots g n Subset.rfl room
  exact ⟨T,w⟩

#print axioms LTriple.swap
#print axioms LTriple.turn
#print axioms LDeck.turn
#print axioms LBase.slots
#print axioms LBase.deck

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T : Finset (Finset α)}
public def lCell (A B C : Finset α) : Finset α :=
  ((B ∩ C) \ A) ∪ (A \ (B ∪ C))

public theorem lCell_rev (A B C : Finset α) : lCell A B C = lCell A C B := by
  unfold lCell;rw [inter_comm B C,union_comm B C]

public theorem lCell_sub (A B C : Finset α) : lCell A B C ⊆ A ∪ B ∪ C := by
  intro x h
  simp only [lCell,mem_inter,mem_union,mem_sdiff] at h ⊢
  tauto

public theorem lCell_disjoint (A B C : Finset α) : Disjoint (lCell A B C) (lCell B A C) := by
  apply disjoint_left.mpr
  intro x h k
  simp only [lCell,mem_inter,mem_union,mem_sdiff] at h k
  tauto

public theorem LBase.inside (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) :
    (D ∩ (A ∪ B ∪ C)).card + a+b+d ≤ 2*t+z+q := by
  have y := p.add_last g.ha g.hb g.hc (l.sub h) (l.avoids D h)
  rw [g.ab,g.ac,g.bc,g.triple] at y
  omega

public theorem LBase.touches (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) :
    2*t ≤ (D ∩ (B ∪ C)).card + a := by
  have eq : D ∩ B ∩ (D ∩ C) = B ∩ C ∩ D := by
    ext x; simp only [mem_inter];tauto
  have y := card_union_add_card_inter (D ∩ B) (D ∩ C)
  rw [←inter_union_distrib_left,eq] at y
  have := p.low (l.sub h) g.hb
  have := p.low (l.sub h) g.hc
  have := l.cut D h
  omega

public theorem LBase.own_cell (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) :
    (D ∩ lCell A B C).card + b+d ≤ z+q+a := by
  have l1 : D ∩ lCell A B C ∪ D ∩ (B ∪ C) ⊆ D ∩ (A ∪ B ∪ C) := by
    intro x e
    simp only [mem_inter,mem_union,lCell,mem_sdiff] at e ⊢
    tauto
  have l2 : D ∩ lCell A B C ∩ (D ∩ (B ∪ C)) ⊆ B ∩ C ∩ D := by
    intro x e
    simp only [mem_inter,mem_union,lCell,mem_sdiff] at e ⊢
    tauto
  have := card_le_card l1
  have := card_le_card l2
  have := l.cut D h
  have := card_union_add_card_inter (D ∩ lCell A B C) (D ∩ (B ∪ C))
  have := p.inside g l h
  have := p.touches g l h
  omega

public theorem LBase.outer (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) :
    (D \ (A ∪ B ∪ C)).card ≤ 3*t+z+a := by
  have rel : D ∩ (B ∪ C) ⊆ D ∩ (A ∪ B ∪ C) := by
    intro x e; simp only [mem_inter,mem_union] at e ⊢;tauto
  have := card_le_card rel
  have := p.touches g l h
  have := card_sdiff_add_card_inter D (A ∪ B ∪ C)
  have := p.size D (l.sub h)
  have := p.shift
  omega

public theorem LBase.shared_outer (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) (m : E ∈ T) (ne : D ≠ E) :
    ((D ∩ E) \ (A ∪ B ∪ C)).card ≤ z+a := by
  have e := p.four g.hb g.hc (l.sub h) (l.sub m) (l.separate D h E m ne)
  have := g.bc
  have := p.low g.hb (l.sub h)
  have := p.low g.hb (l.sub m)
  have := p.low g.hc (l.sub h)
  have := p.low g.hc (l.sub m)
  have := l.cut D h
  have := l.cut E m
  have rel : (D ∩ E) \ (A ∪ B ∪ C) ⊆ (D ∩ E) \ (B ∪ C) := by
    intro x v; simp only [mem_union,mem_sdiff] at v ⊢;tauto
  have := card_le_card rel
  omega

#print axioms lCell_rev
#print axioms lCell_sub
#print axioms lCell_disjoint
#print axioms LBase.inside
#print axioms LBase.touches
#print axioms LBase.own_cell
#print axioms LBase.outer
#print axioms LBase.shared_outer

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public def lFreq (T : Finset (Finset α)) (x : α) : ℕ := freq T id x

public theorem lFreq_le (T : Finset (Finset α)) (x : α) : lFreq T x ≤ T.card :=
  freq_le T id x

public theorem lFreq_formula (T : Finset (Finset α)) (x : α) :
    lFreq T x = ∑ D ∈ T, (if x ∈ D then 1 else 0 : ℕ) := freq_sum T id x

public theorem lFreq_sum (T : Finset (Finset α)) (H : Finset α) :
    (∑ D ∈ T, (H ∩ D).card) = ∑ x ∈ H, lFreq T x := count_points T id H

public theorem lin_one_count (H D : Finset α) (T : Finset (Finset α)) :
    (∑ E ∈ T, (D ∩ E ∩ H).card) = ∑ x ∈ H, if x ∈ D then lFreq T x else 0 := by
  have eq : ∀ E : Finset α, D ∩ E ∩ H = H ∩ D ∩ E :=
    fun E => by rw [inter_comm _ H,←inter_assoc]
  simp_rw [eq]
  rw [lFreq_sum,←sum_filter,show H.filter (· ∈ D) = H ∩ D by ext; simp]

public theorem lin_both_count (T T' : Finset (Finset α)) (H : Finset α) :
    (∑ D ∈ T, ∑ E ∈ T', (D ∩ E ∩ H).card) = ∑ x ∈ H, lFreq T x * lFreq T' x := by
  simp_rw [lin_one_count]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [lFreq_formula T,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

public def lOuter (T T' : Finset (Finset α)) (H : Finset α) : ℕ :=
  ∑ D ∈ T, ∑ E ∈ T', ((D ∩ E) \ H).card

public theorem lin_outer_count (T T' : Finset (Finset α)) (H U : Finset α)
    (all : ∀ D ∈ T, D ⊆ U) :
    lOuter T T' H = ∑ x ∈ U \ H, lFreq T x * lFreq T' x := by
  unfold lOuter
  rw [←lin_both_count]
  apply sum_congr rfl
  intro D h
  apply sum_congr rfl
  intro E _
  rw [←inter_sdiff_assoc, inter_eq_left.mpr
    (show D ∩ E ⊆ U from Subset.trans inter_subset_left (all D h))]

public theorem lin_twice (i j : ℕ) : 2*(i*j) ≤ i*i + j*j := by
  rcases Nat.le_total i j with h|h
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]; nlinarith
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
  rw [e]; nlinarith

public theorem lin_cross_outer (T T' : Finset (Finset α)) (H : Finset α) :
    2*lOuter T T' H ≤ lOuter T T H + lOuter T' T' H := by
  let U := (T ∪ T').biUnion id
  have a : ∀ D ∈ T, D ⊆ U := by
    intro D e x h
    exact mem_biUnion.mpr ⟨D,mem_union_left _ e,h⟩
  have b : ∀ D ∈ T', D ⊆ U := by
    intro D e x h
    exact mem_biUnion.mpr ⟨D,mem_union_right _ e,h⟩
  rw [lin_outer_count T T' H U a,lin_outer_count T T H U a,lin_outer_count T' T' H U b,
    mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  exact lin_twice (lFreq T x) (lFreq T' x)

#print axioms lFreq_le
#print axioms lFreq_formula
#print axioms lFreq_sum
#print axioms lin_one_count
#print axioms lin_both_count
#print axioms lin_outer_count
#print axioms lin_twice
#print axioms lin_cross_outer

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public structure LScale (t z u n : ℕ) : Prop where
  positive : z ≤ 5*u
  many : 6000 ≤ n
  fit : (n+1)*u ≤ t
  last : t < (n+2)*u

omit [DecidableEq α] in
public theorem LBase.scale (p : LBase t r z F) (uz : z ≤ 5*u) (uu : u ≤ z) :
    ∃ n, LScale t z u n := by
  have := p.positive
  have pos : 0 < u := by omega
  have large : 6001 ≤ t/u := by
    rw [Nat.le_div_iff_mul_le pos]
    have := p.room
    omega
  refine ⟨t/u-1,uz,by omega,?_,?_⟩
  · rw [show t/u-1+1=t/u by omega]
    exact Nat.div_mul_le_self t u
  rw [←Nat.div_lt_iff_lt_mul pos]
  omega

public theorem LScale.diagonal (l : LScale t z u n) (aa : a ≤ u) :
    2*(3*t+z+a) ≤ 7*(n*u) := by
  have h := l.last
  rw [Nat.add_mul] at h
  have := l.positive
  have := Nat.mul_le_mul_right u (show 50 ≤ n by have := l.many;omega)
  omega

public theorem LBase.one_outer (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (h : D ∈ T) :
    (∑ E ∈ T, ((D ∩ E) \ (A ∪ B ∪ C)).card) ≤ n*(z+a)+(3*t+z+a) := by
  calc
    _ ≤ ∑ E ∈ T, ((z+a) + if E=D then 3*t+z+a else 0) := by
      apply sum_le_sum
      intro E hh
      split
      · next eq =>
          subst E
          rw [inter_self]
          have := p.outer g l h
          omega
      next ne =>
        have := p.shared_outer g l h hh (Ne.symm ne)
        omega
    _ = _ := by simp [sum_add_distrib,h,l.count]

public theorem LBase.same_outer (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (k : LScale t z u n) (aa : a ≤ u) :
    2*lOuter T T (A ∪ B ∪ C) ≤ n*n*(2*(z+a)+7*u) := by
  have hd := k.diagonal aa
  have s : lOuter T T (A ∪ B ∪ C) ≤ ∑ _D ∈ T, (n*(z+a)+(3*t+z+a)) :=
    sum_le_sum (fun _ h => p.one_outer g l h)
  rw [sum_const,nsmul_eq_mul,l.count] at s
  have h := Nat.mul_le_mul_left n hd
  calc
    _ ≤ 2*(n*(n*(z+a)+(3*t+z+a))) := Nat.mul_le_mul_left _ s
    _ = n*n*(2*(z+a)) + n*(2*(3*t+z+a)) := by ring
    _ ≤ n*n*(2*(z+a)) + n*(7*(n*u)) := Nat.add_le_add_left h _
    _ = _ := by ring

public theorem LBase.mixed_outer (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T')
    (k : LScale t z u n) (aa : a ≤ u) (bb : b ≤ u) :
    2*lOuter T T' (A ∪ B ∪ C) ≤ n*n*(2*z+a+b+7*u) := by
  have left := p.same_outer g l k aa
  have right := p.same_outer g.swap l' k bb
  rw [union_comm B A] at right
  have h := lin_cross_outer T T' (A ∪ B ∪ C)
  have e : n*n*(2*(z+a)+7*u) + n*n*(2*(z+b)+7*u) = 2*(n*n*(2*z+a+b+7*u)) := by ring
  omega

#print axioms LBase.scale
#print axioms LScale.diagonal
#print axioms LBase.one_outer
#print axioms LBase.same_outer
#print axioms LBase.mixed_outer

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_partition (none : Disjoint (A ∩ B ∩ C) D) (E : Finset α) :
    D ∩ E ⊆ D ∩ E ∩ lCell C A B ∪ ((D ∩ E) \ (A ∪ B ∪ C)) ∪
      (D ∩ lCell A B C) ∪ (E ∩ lCell B A C) := by
  intro x hx
  have n : x ∉ A ∩ B ∩ C := disjoint_left.mp none.symm (mem_inter.mp hx).1
  by_cases outside : x ∈ A ∪ B ∪ C
  · have abc : x ∈ lCell A B C ∨ x ∈ lCell B A C ∨ x ∈ lCell C A B := by
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;>
        simp [lCell,a,b,c] at outside n ⊢
    obtain ⟨xd,xe⟩ := mem_inter.mp hx
    rcases abc with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨xd,h⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨xe,h⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)))
  exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,outside⟩)))

public theorem LBase.per_pair (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T') (h : D ∈ T) (j : E ∈ T') :
    t+2*d ≤ (D ∩ E ∩ lCell C A B).card + ((D ∩ E) \ (A ∪ B ∪ C)).card + 2*(z+q) := by
  have := p.own_cell g l h
  have := p.own_cell g.swap l' j
  have := p.low (l.sub h) (l'.sub j)
  have := card_le_card (lin_partition (l.avoids D h) E)
  have := card_union_le (D ∩ E ∩ lCell C A B) ((D ∩ E) \ (A ∪ B ∪ C))
  have := card_union_le (D ∩ E ∩ lCell C A B ∪ ((D ∩ E) \ (A ∪ B ∪ C))) (D ∩ lCell A B C)
  have := card_union_le (D ∩ E ∩ lCell C A B ∪ ((D ∩ E) \ (A ∪ B ∪ C)) ∪ (D ∩ lCell A B C))
    (E ∩ lCell B A C)
  omega

public theorem LBase.all_pairs (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T') :
    n*n*(t+2*d) ≤ (∑ x ∈ lCell C A B, lFreq T x * lFreq T' x) +
      lOuter T T' (A ∪ B ∪ C) + n*n*(2*(z+q)) := by
  have e : (∑ _D ∈ T, ∑ _E ∈ T', (t+2*d)) ≤
      ∑ D ∈ T, ∑ E ∈ T', ((D ∩ E ∩ lCell C A B).card +
        ((D ∩ E) \ (A ∪ B ∪ C)).card + 2*(z+q)) :=
    sum_le_sum (fun _ h => sum_le_sum (fun _ j => p.per_pair g l l' h j))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,l.count,l'.count,←Nat.mul_assoc] at e
  rw [←lin_both_count,Nat.left_distrib (n*n) t (2*d),←Nat.mul_assoc (n*n) 2 d,
    ←Nat.mul_assoc (n*n) 2 (z+q)]
  exact e

public theorem LBase.mixed (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T')
    (k : LScale t z u n) (aa : a ≤ u) (bb : b ≤ u)
    (fit : 4*(z+q) + (2*z+a+b+7*u) ≤ 2*h + 4*d) :
    n*n*t ≤ (∑ x ∈ lCell C A B, lFreq T x * lFreq T' x) + n*n*h := by
  have j := p.all_pairs g l l'
  have r1 := p.mixed_outer g l l' k aa bb
  have r2 := Nat.mul_le_mul_left (n*n) fit
  have e : n*n*(t+2*d) = n*n*t+2*(n*n*d) := by ring
  have w : n*n*(4*(z+q)+(2*z+a+b+7*u)) =
      2*(n*n*(2*(z+q)))+n*n*(2*z+a+b+7*u) := by ring
  have y : n*n*(2*h+4*d) = 2*(n*n*h)+4*(n*n*d) := by ring
  omega

public theorem LBase.mixed_start (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T')
    (k : LScale t z u n) (aa : a ≤ u) (bb : b ≤ u) (qd : q ≤ d) (sum : a+b+7*u+3 ≤ 4*z) :
    n*n*t ≤ (∑ x ∈ lCell C A B, lFreq T x * lFreq T' x) + n*n*(5*z-1) :=
  p.mixed g l l' k aa bb (by omega)

#print axioms lin_partition
#print axioms LBase.per_pair
#print axioms LBase.all_pairs
#print axioms LBase.mixed
#print axioms LBase.mixed_start

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_take_first (c : T'.card=n) (pos : 0<n)
    (low : n*n*t ≤ (∑ x ∈ G, lFreq T x * lFreq T' x) + n*n*h) :
    n*t ≤ (∑ x ∈ G, lFreq T x) + n*h := by
  have sm : (∑ x ∈ G, lFreq T x * lFreq T' x) ≤ n * ∑ x ∈ G, lFreq T x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_left _ ((lFreq_le T' x).trans c.le)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.left_distrib,←Nat.mul_assoc,←Nat.mul_assoc]
  omega

public theorem LBase.room_cell (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (aa : a ≤ z) (bb : b ≤ z) : t ≤ (lCell C A B).card := by
  have e := card_union_le (C ∩ A) (C ∩ B)
  rw [←inter_union_distrib_left,inter_comm C A,inter_comm C B,g.ac,g.bc] at e
  have := card_sdiff_add_card_inter C (A ∪ B)
  have := card_le_card (show C \ (A ∪ B) ⊆ lCell C A B from subset_union_right)
  have := p.size C g.hc
  have := p.shift
  have := p.room
  have := p.positive
  omega

public theorem LBase.two_cells (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (small : q ≤ d) :
    (∑ x ∈ lCell B A C, lFreq T x) + (∑ x ∈ lCell C A B, lFreq T x) ≤ n*(2*t+z) := by
  have dj : Disjoint (lCell B A C) (lCell C A B) := by
    rw [lCell_rev B A C,lCell_rev C A B]
    exact lCell_disjoint _ _ _
  have sub : lCell B A C ∪ lCell C A B ⊆ A ∪ B ∪ C := by
    apply union_subset
    · rw [union_comm A B];exact lCell_sub _ _ _
    rw [union_comm (A ∪ B),←union_assoc];exact lCell_sub _ _ _
  rw [←sum_union dj,←lFreq_sum]
  have ma : ∀ D ∈ T, ((lCell B A C ∪ lCell C A B) ∩ D).card ≤ 2*t+z := by
    intro D h
    rw [inter_comm]
    have := card_le_card (inter_subset_inter (Subset.rfl : D ⊆ D) sub)
    have := p.inside g l h
    omega
  have y := sum_le_card_nsmul _ _ _ ma
  rwa [nsmul_eq_mul,l.count] at y

public theorem LBase.other_cell (p : LBase t r z F) (g : LTriple t F A B C a b d q)
    (l : LDeck F A B C a n T) (k : LScale t z u n)
    (aa : a ≤ u) (bb : b ≤ u) (dd : d ≤ u) (qb : q ≤ b) (qd : q ≤ d) (sum : a+d+7*u+3 ≤ 4*z) :
    (∑ x ∈ lCell C A B, lFreq T x) ≤ n*(t+(z+(5*z-1))) := by
  obtain ⟨O,l'⟩ := p.deck g.turn.swap (by omega) dd k.fit
  have h := p.mixed_start g.turn l.turn l' k aa dd qb sum
  have lo := lin_take_first l'.count (by have := k.many;omega) h
  have hi := p.two_cells g l qd
  have e : n*(t+(z+(5*z-1)))+n*t = n*(2*t+z)+n*(5*z-1) := by ring
  omega

#print axioms lin_take_first
#print axioms LBase.room_cell
#print axioms LBase.two_cells
#print axioms LBase.other_cell

end Nano.Delayed

/-! ## 3. Initial parts from joint scores and 64 representatives -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lin_pick_high (f : α → ℕ) (k : ℕ) (size : k ≤ G.card) :
    ∃ X ⊆ G, X.card = k ∧ ∀ x ∈ X, ∀ y ∈ G \ X, f y ≤ f x := by
  induction k generalizing G with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,maxx⟩ := exists_max_image G f (card_pos.mp (by omega))
    obtain ⟨U,sub,sz,hi⟩ := ih (show k ≤ (G.erase x).card by rw [card_erase_of_mem hx];omega)
    have no : x ∉ U := fun g => (mem_erase.mp (sub g)).1 rfl
    refine ⟨insert x U,insert_subset hx (Subset.trans sub (erase_subset _ _)),
      by rw [card_insert_of_notMem no,sz],?_⟩
    intro w hw y hy
    obtain ⟨yg,out⟩ := mem_sdiff.mp hy
    rcases mem_insert.mp hw with e|h
    · rw [e];exact maxx _ yg
    have ne : y ≠ x := fun e => out (e.symm ▸ mem_insert_self _ _)
    exact hi _ h _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,yg⟩,fun v => out (mem_insert_of_mem v)⟩)

#print axioms lin_pick_high

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {p f g : α → ℕ} {u₁ u₂ v₁ v₂ i j : ℕ}

public theorem tw_step (xg : X ⊆ G) (xc : X.card=t) (yc : Y.card=t)
    (yg : Y ⊆ G) (small : X.sum p < k) (large : k ≤ Y.sum p)
    (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (top : ∀ y ∈ Y, ∀ x ∈ G \ Y, g x ≤ g y) :
    ∃ B ⊆ G, B.card=t ∧ (B \ Y).card < (X \ Y).card ∧
      X.sum g ≤ B.sum g ∧ B.sum p ≤ X.sum p+n ∧ X.sum f ≤ B.sum f+n := by
  have ne : X ≠ Y := by rintro rfl;omega
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ X ⊆ Y from
    fun h => ne (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ X from
    fun h => ne (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨xX,xy⟩ := mem_sdiff.mp hx
  obtain ⟨yY,yx⟩ := mem_sdiff.mp hy
  have no : y ∉ X.erase x := fun h => yx (erase_subset _ _ h)
  refine ⟨insert y (X.erase x),insert_subset (yg yY) (Subset.trans (erase_subset _ _) xg),
    ?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem no,card_erase_of_mem xX]
    have := card_pos.mpr (show X.Nonempty from ⟨x,xX⟩)
    omega
  · rw [insert_sdiff_of_mem _ yY,erase_sdiff_comm,card_erase_of_mem hx]
    have := card_pos.mpr (show (X \ Y).Nonempty from ⟨x,hx⟩)
    omega
  · have := top y yY x (mem_sdiff.mpr ⟨xg xX,xy⟩)
    rw [sum_insert no,←sum_erase_add X _ xX]
    omega
  · have := cp y (yg yY)
    rw [sum_insert no,←sum_erase_add X _ xX]
    omega
  · have := cf x (xg xX)
    rw [sum_insert no,←sum_erase_add X _ xX]
    omega

public theorem tw_cross (xg : X ⊆ G) (xc : X.card=t) (yc : Y.card=t)
    (yg : Y ⊆ G) (small : X.sum p < k) (large : k ≤ Y.sum p)
    (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (top : ∀ y ∈ Y, ∀ x ∈ G \ Y, g x ≤ g y) :
    ∃ A ⊆ G, ∃ B ⊆ G, A.card=t ∧ B.card=t ∧ A.sum p < k ∧ k ≤ B.sum p ∧
      X.sum g ≤ A.sum g ∧ A.sum g ≤ B.sum g ∧ B.sum p ≤ A.sum p+n ∧ A.sum f ≤ B.sum f+n := by
  let C := G.powerset.filter fun W => W.card=t ∧ W.sum p < k ∧ X.sum g ≤ W.sum g
  have cx : X ∈ C := mem_filter.mpr ⟨mem_powerset.mpr xg,xc,small,le_rfl⟩
  obtain ⟨A,u,min⟩ := exists_min_image C (fun Z => (Z \ Y).card) ⟨X,cx⟩
  obtain ⟨a,c,l,b⟩ := mem_filter.mp u
  have ag := mem_powerset.mp a
  obtain ⟨B,z,w,d,e,r,s⟩ := tw_step ag c yc yg l large cp cf top
  refine ⟨A,ag,B,z,c,w,l,?_,b,e,r,s⟩
  by_contra ng
  exact Nat.not_lt_of_le (min B (mem_filter.mpr ⟨mem_powerset.mpr z,w,by omega,b.trans e⟩)) d

public theorem tw_gap (lo : u₁ < k)
    (score : (i+j)*k < i*u₁+j*v₁+j) : k ≤ v₁ := by
  by_contra ng
  have e := Nat.mul_le_mul_left i lo.le
  have d := Nat.mul_le_mul_left j (show v₁+1 ≤ k by omega)
  rw [Nat.mul_add,Nat.mul_one] at d
  rw [Nat.add_mul] at score
  omega

public theorem tw_total
    (score : (i+j)*k < i*u₁+j*v₁+j)
    (order : (i ≤ j ∧ k ≤ u₁) ∨ (j ≤ i ∧ u₁ ≤ k)) :
    2*k ≤ u₁+v₁ := by
  have comp : i*u₁+j*k ≤ j*u₁+i*k := by
    rcases order with ⟨a,b⟩|⟨a,b⟩ <;> nlinarith
  by_contra ng
  have d := Nat.mul_le_mul_left j (show u₁+v₁+1 ≤ 2*k by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.mul_assoc,mul_comm j 2,Nat.mul_assoc] at d
  rw [Nat.add_mul] at score
  omega

public theorem tw_round (lo : u₁ < k) (hi : k ≤ u₂)
    (a : (i+j)*k < i*u₁+j*v₁+j) (b : (i+j)*k < i*u₂+j*v₂+j)
    (du : u₂ ≤ u₁+n) (dv : v₁ ≤ v₂+n) :
    (k ≤ u₁+n/2 ∧ k ≤ v₁+n/2) ∨ (k ≤ u₂+n/2 ∧ k ≤ v₂+n/2) := by
  have x := tw_gap lo a
  rcases le_total i j with e|e
  · have := tw_total b (.inl ⟨e,hi⟩)
    omega
  · have := tw_total a (.inr ⟨e,lo.le⟩)
    omega

omit [DecidableEq α] in
public theorem tw_score (p f : α → ℕ) (i j : ℕ) (X : Finset α) :
    (∑ x ∈ X, (i*p x+j*f x)) = i*X.sum p+j*X.sum f := by
  rw [sum_add_distrib,←mul_sum,←mul_sum]

omit [DecidableEq α] in
public theorem tw_bound (cf : ∀ x ∈ G, f x ≤ n) (xg : X ⊆ G) (xc : X.card=t)
    (lo : X.sum p < k) (s : (i+j)*k ≤ i*X.sum p+j*X.sum f) : i ≤ j*(t*n) := by
  have sm : X.sum f ≤ t*n := by
    have := sum_le_card_nsmul X f n fun x hx => cf x (xg hx)
    rwa [xc,nsmul_eq_mul] at this
  have d := Nat.mul_le_mul_left i (show X.sum p+1 ≤ k by omega)
  rw [Nat.mul_add,Nat.mul_one] at d
  rw [Nat.add_mul] at s
  have := Nat.mul_le_mul_left j sm
  omega

public theorem tw_dual (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (kt : k ≤ t*n)
    (support : ∀ i j : ℕ, ∃ Y ⊆ G, Y.card=t ∧
      (∀ y ∈ Y, ∀ x ∈ G \ Y, i*p x+j*f x ≤ i*p y+j*f y) ∧
      (i+j)*k ≤ i*Y.sum p+j*Y.sum f) :
    ∃ Z ⊆ G, Z.card=t ∧ k ≤ Z.sum p+n/2 ∧ k ≤ Z.sum f+n/2 := by
  classical
  let j := t*n+1
  let goal := fun i : ℕ => ∃ X ⊆ G, X.card=t ∧ X.sum p < k ∧
    (i+j)*k ≤ i*X.sum p+j*X.sum f
  obtain ⟨W,wg,wc,_,b⟩ := support 0 j
  have pos : 0 < j := by unfold j;omega
  have fw : k ≤ W.sum f := by
    simp only [zero_add,zero_mul] at b
    exact Nat.le_of_mul_le_mul_left b pos
  by_cases pw : k ≤ W.sum p
  · exact ⟨W,wg,wc,by omega,by omega⟩
  let C := (range (j*(t*n)+1)).filter goal
  have c : 0 ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega),W,wg,wc,by omega,b⟩
  obtain ⟨i,u,maxi⟩ := exists_max_image C id ⟨0,c⟩
  obtain ⟨X,xg,xc,lo,s⟩ := (mem_filter.mp u).2
  obtain ⟨Y,yg,yc,top,s'⟩ := support (i+1) j
  have hi : k ≤ Y.sum p := by
    by_contra ng
    have bd := tw_bound cf yg yc (show Y.sum p < k by omega) s'
    have m := maxi (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),Y,yg,yc,by omega,s'⟩)
    simp at m
  let g := fun x => (i+1)*p x+j*f x
  obtain ⟨A,ag,B,bg,ac,bc,h,h',a₁,a₂,p₁,f₁⟩ :=
    tw_cross (g:=g) xg xc yc yg lo hi cp cf top
  have first : (i+1+j)*k < (i+1)*A.sum p+j*A.sum f+j := by
    unfold g at a₁
    rw [tw_score,tw_score] at a₁
    rw [show i+1+j=i+j+1 by omega,Nat.succ_mul]
    rw [Nat.succ_mul] at a₁
    unfold j at *
    omega
  have next : (i+1+j)*k < (i+1)*B.sum p+j*B.sum f+j := by
    unfold g at a₂
    rw [tw_score,tw_score] at a₂
    omega
  rcases tw_round h h' first next p₁ f₁ with e|e
  · exact ⟨A,ag,ac,e⟩
  · exact ⟨B,bg,bc,e⟩

#print axioms tw_step
#print axioms tw_cross
#print axioms tw_gap
#print axioms tw_total
#print axioms tw_round
#print axioms tw_score
#print axioms tw_bound
#print axioms tw_dual

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {p f g : α → ℕ} {u₁ u₂ v₁ v₂ i j : ℕ}

public theorem tw_limit (xg : X ⊆ G) (xc : X.card=t) (pt : 0 < t)
    (top : ∀ y ∈ X, ∀ x ∈ G \ X, g x ≤ g y)
    (cp : ∀ x ∈ G, p x ≤ n) (cg : ∀ x ∈ G, g x ≤ k)
    (mass : G.sum p ≤ n*(t+d)) :
    (∑ x ∈ G, p x*g x) ≤ n*X.sum g + k*(n*d) := by
  obtain ⟨y,hy,low⟩ := exists_min_image X g (card_pos.mp (by omega))
  let m := g y
  have sm : m ≤ k := cg _ (xg hy)
  have out : (∑ x ∈ G \ X, p x*g x) ≤ (∑ x ∈ G \ X, p x)*m := by
    rw [sum_mul]
    exact sum_le_sum (fun x hx => Nat.mul_le_mul_left _ (top y hy x hx))
  have inn : (∑ x ∈ X, (p x*g x + m*n)) ≤ ∑ x ∈ X, (n*g x+p x*m) := by
    apply sum_le_sum
    intro x h
    have := low x h
    have := cp x (xg h)
    unfold m
    nlinarith
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,xc,sum_add_distrib,←mul_sum,←sum_mul] at inn
  simp only [Nat.cast_id] at inn
  have mt : (∑ x ∈ G \ X, p x)*m + (∑ x ∈ X, p x)*m ≤ t*(m*n)+k*(n*d) := by
    rw [←Nat.add_mul,sum_sdiff xg]
    calc
      _ ≤ n*(t+d)*m := Nat.mul_le_mul_right _ mass
      _ = t*(m*n)+m*(n*d) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ sm) _
  have s := sum_sdiff (f:=fun i => p i*g i) xg
  change _ ≤ n*(∑ x ∈ X, g x)+_
  omega

public theorem tw_weighted (pn : 0 < n) (pt : 0 < t)
    (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (tg : t ≤ G.card) (mass : G.sum p ≤ n*(t+d))
    (cross : n*n*t ≤ (∑ x ∈ G, p x*f x) + n*n*b)
    (pref : (∑ x ∈ G, p x*f x) ≤ ∑ x ∈ G, p x*p x) :
    ∃ Z ⊆ G, Z.card=t ∧ n*t ≤ Z.sum p+n*(b+d)+n/2 ∧ n*t ≤ Z.sum f+n*(b+d)+n/2 := by
  let k := n*t-n*(b+d)
  have kt : k ≤ t*n := by unfold k;rw [Nat.mul_comm t];omega
  suffices ∃ Z ⊆ G, Z.card=t ∧ k ≤ Z.sum p+n/2 ∧ k ≤ Z.sum f+n/2 by
    obtain ⟨Z,z,h,a,e⟩ := this
    unfold k at *
    exact ⟨Z,z,h,by omega,by omega⟩
  apply tw_dual cp cf kt
  intro i j
  let g := fun x => i*p x+j*f x
  obtain ⟨Y,yg,yc,top⟩ := lin_pick_high g t tg
  refine ⟨Y,yg,yc,top,?_⟩
  have high : ∀ x ∈ G, g x ≤ (i+j)*n := by
    intro x h
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cp x h)) (Nat.mul_le_mul_left _ (cf x h))
  have ew : (∑ x ∈ G, p x*g x) =
      i*(∑ x ∈ G, p x*p x)+j*(∑ x ∈ G, p x*f x) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold g
    ring
  have lim := tw_limit yg yc pt top cp high mass
  have cr := Nat.mul_le_mul_left (i+j) cross
  have u := Nat.mul_le_mul_left i pref
  rw [Nat.left_distrib,Nat.right_distrib i j (∑ x ∈ G, p x*f x)] at cr
  have step : n*((i+j)*(n*t)) ≤ n*(Y.sum g+(i+j)*(n*(b+d))) := by
    calc
      _ = (i+j)*(n*n*t) := by ring
      _ ≤ n*Y.sum g+(i+j)*n*(n*d)+(i+j)*(n*n*b) := by omega
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left step pn
  unfold g at this
  rw [tw_score] at this
  unfold k
  rw [Nat.mul_sub]
  omega

public theorem tw_simultaneous (pn : 0 < n) (pt : 0 < t)
    (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (tg : t ≤ G.card) (mp : G.sum p ≤ n*(t+d)) (mf : G.sum f ≤ n*(t+d))
    (cross : n*n*t ≤ (∑ x ∈ G, p x*f x) + n*n*b) :
    ∃ Z ⊆ G, Z.card=t ∧ n*t ≤ Z.sum p+n*(b+d)+n/2 ∧ n*t ≤ Z.sum f+n*(b+d)+n/2 := by
  have core : 2*(∑ x ∈ G, p x*f x) ≤
      (∑ x ∈ G, p x*p x) + ∑ x ∈ G, f x*f x := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun x _ => by nlinarith [sq_nonneg ((p x : ℤ)-f x)])
  by_cases a : (∑ x ∈ G, p x*f x) ≤ ∑ x ∈ G, p x*p x
  · exact tw_weighted pn pt cp cf tg mp cross a
  have c : (∑ x ∈ G, f x*p x) = ∑ x ∈ G, p x*f x :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  obtain ⟨Z,u,w,m,e⟩ := tw_weighted (b:=b) pn pt cf cp tg mf (by rw [c];exact cross) (by omega)
  exact ⟨Z,u,w,e,m⟩

#print axioms tw_limit
#print axioms tw_weighted
#print axioms tw_simultaneous

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem tw_per_side {p f : α → ℕ} (pn : 0 < n) (pt : 0 < t)
    (cp : ∀ x ∈ G, p x ≤ n) (cf : ∀ x ∈ G, f x ≤ n)
    (tg : t ≤ G.card) (mp : G.sum p ≤ n*(t+d)) (mf : G.sum f ≤ n*(t+d))
    (cross : n*n*t ≤ (∑ x ∈ G, p x*f x) + n*n*b) :
    ∃ Z ⊆ G, Z.card=t ∧ 2*(n*t) ≤ 2*(Z.sum p)+n*(2*(b+d)+1) ∧
                           2*(n*t) ≤ 2*(Z.sum f)+n*(2*(b+d)+1) := by
  obtain ⟨Z,h,c,a,g⟩ := tw_simultaneous pn pt cp cf tg mp mf cross
  have v : n*(2*(b+d)+1)=2*(n*(b+d))+n := by ring
  exact ⟨Z,h,c,by omega,by omega⟩

#print axioms tw_per_side

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public structure LSeed (t z : ℕ) (F : Finset (Finset α)) (A B C : Finset α)
    (a b d q : ℕ) : Prop extends LTriple t F A B C a b d q where
  qa : q ≤ a
  qb : q ≤ b
  qd : q ≤ d
  small : a+b+d ≤ z

public theorem LSeed.swap (g : LSeed t z F A B C a b d q) : LSeed t z F B A C b a d q :=
  ⟨g.toLTriple.swap,g.qb,g.qa,g.qd,by rw [Nat.add_comm b];exact g.small⟩

public theorem LSeed.turn (g : LSeed t z F A B C a b d q) : LSeed t z F A C B a d b q :=
  ⟨g.toLTriple.turn,g.qa,g.qd,g.qb,by have := g.small;omega⟩

public theorem tw_third (p : LBase t r z F)
    (ha : A ∈ F) (hb : B ∈ F) (sab : (A ∩ B).card=t+s) (st : s ≤ t) :
    ∃ C ∈ F, (A ∩ B ∩ C).card ≤ s ∧
       2*((A ∩ C).card+(B ∩ C).card)+s ≤ 4*t+z+2*(A ∩ B ∩ C).card := by
  obtain ⟨U,u,c⟩ := exists_subset_card_eq (show t ≤ (A ∩ B).card by omega)
  obtain ⟨C,hc,out⟩ := p.free U c.le
  have sm : (A ∩ B ∩ C).card ≤ s := by have := card_avoids u out;omega
  obtain ⟨V,v,w,d⟩ := exists_subsuperset_card_eq
    (show A ∩ B ∩ C ⊆ A ∩ B from inter_subset_left) (sm.trans st) (by omega)
  obtain ⟨D,hd,od⟩ := p.free V d.le
  have sm' : (A ∩ B ∩ D).card ≤ s := by have := card_avoids w od;omega
  have e := p.four ha hb hc hd (Disjoint.mono_left v od)
  by_cases g : 2*((A ∩ C).card+(B ∩ C).card)+s ≤ 4*t+z+2*(A ∩ B ∩ C).card
  · exact ⟨C,hc,sm,g⟩
  exact ⟨D,hd,sm',by omega⟩

public structure TwSeed (t z u : ℕ) (F : Finset (Finset α)) (A B C : Finset α)
    (a b d q : ℕ) : Prop extends LSeed t z F A B C a b d q where
  aU : a ≤ u
  bU : b ≤ u
  dU : d ≤ u
  pairAB : a+b+7*u+3 ≤ 4*z
  pairAD : a+d+7*u+3 ≤ 4*z
  pairBD : b+d+7*u+3 ≤ 4*z

public theorem TwSeed.swap (g : TwSeed t z u F A B C a b d q) :
    TwSeed t z u F B A C b a d q :=
  ⟨g.toLSeed.swap,g.bU,g.aU,g.dU,by rw [Nat.add_comm b];exact g.pairAB,g.pairBD,g.pairAD⟩

public theorem TwSeed.turn (g : TwSeed t z u F A B C a b d q) :
    TwSeed t z u F A C B a d b q :=
  ⟨g.toLSeed.turn,g.aU,g.dU,g.bU,g.pairAD,g.pairAB,by rw [Nat.add_comm d];exact g.pairBD⟩

public theorem tw_seed (p : LBase t r z F) :
    ∃ A B C a b d q u, TwSeed t z u F A B C a b d q ∧ z ≤ 5*u ∧ 2*u ≤ z := by
  obtain ⟨A,ha,B,hb,bd,lo⟩ := p.least
  have := p.low ha hb
  have := p.shift
  have := p.room
  let d := (A ∩ B).card - t
  have ab : (A ∩ B).card=t+d := by unfold d;omega
  obtain ⟨C,hc,qd,w⟩ := tw_third p ha hb ab (by omega)
  let a := (B ∩ C).card - t
  let b := (A ∩ C).card - t
  let q := (A ∩ B ∩ C).card
  let u := (z-d)/2
  have ueq : u=(z-d)/2 := rfl
  have := lo B hb C hc
  have := lo A ha C hc
  have bc : (B ∩ C).card=t+a := by unfold a;omega
  have ac : (A ∩ C).card=t+b := by unfold b;omega
  change q ≤ d at qd
  change _ ≤ 4*t+z+2*q at w
  refine ⟨A,B,C,a,b,d,q,u,⟨⟨⟨ha,hb,hc,bc,ac,ab,rfl⟩,?_,?_,qd,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> omega

public def linRich (t n z : ℕ) (T : Finset (Finset α)) (X : Finset α) : Prop :=
  2*(n*t) ≤ 2*(∑ x ∈ X, lFreq T x) + n*(2*((5*z-1)+(z+(5*z-1)))+1)

public theorem LBase.place (p : LBase t r z F) (g : TwSeed t z u F A B C a b d q)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T')
    (k : LScale t z u n) :
    ∃ X ⊆ lCell C A B, X.card=t ∧ linRich t n z T X ∧ linRich t n z T' X := by
  have := g.small
  have aa : a ≤ z := by omega
  have bb : b ≤ z := by omega
  have dd : d ≤ z := by omega
  have h := p.other_cell g.toLTriple l k g.aU g.bU g.dU g.qb g.qd g.pairAD
  have e := p.other_cell g.swap.toLTriple l' k g.bU g.aU g.dU g.qa g.qd g.pairBD
  rw [lCell_rev C B A] at e
  have m := p.mixed_start g.toLTriple l l' k g.aU g.bU g.qd g.pairAB
  have cp : ∀ x ∈ lCell C A B, lFreq T x ≤ n := fun x _ => (lFreq_le T x).trans l.count.le
  have cf : ∀ x ∈ lCell C A B, lFreq T' x ≤ n := fun x _ => (lFreq_le T' x).trans l'.count.le
  exact tw_per_side (by have := k.many;omega) p.pos cp cf
    (p.room_cell g.toLTriple aa bb) h e m

public theorem linRich.total (c : T.card=n) (p : linRich t n z T X) (q : linRich t n z T Y)
    (sx : X.card=t) (sy : Y.card=t) (d : Disjoint X Y) :
    (∑ D ∈ T, ((X ∪ Y) \ D).card) ≤ n*(2*((5*z-1)+(z+(5*z-1)))+1) := by
  have e : (∑ D ∈ T, ((X ∪ Y) \ D).card) + (∑ D ∈ T, ((X ∪ Y) ∩ D).card) = n*(t+t) := by
    rw [←sum_add_distrib]
    apply Eq.trans (sum_const_nat (m:=t+t) (fun D _ => by
      rw [card_sdiff_add_card_inter,card_union_of_disjoint d,sx,sy]))
    rw [c]
  rw [lFreq_sum,sum_union d,Nat.left_distrib] at e
  unfold linRich at p q
  omega

#print axioms LSeed.swap
#print axioms LSeed.turn
#print axioms tw_third
#print axioms TwSeed.swap
#print axioms TwSeed.turn
#print axioms tw_seed
#print axioms LBase.place
#print axioms linRich.total

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_retain (c : T.card=n) (avg : (∑ D ∈ T, (R \ D).card) ≤ n*a)
    (strict : n*a < (n-63)*b) :
    ∃ S : Finset (Finset α), S ⊆ T ∧ S.card=64 ∧ ∀ D ∈ S, (R \ D).card ≤ b := by
  let G := T.filter (fun D => (R \ D).card ≤ b)
  have gs : G ⊆ T := filter_subset _ _
  have ge : 64 ≤ G.card := by
    by_contra ng
    have low : (T \ G).card*b ≤ ∑ D ∈ T \ G, (R \ D).card := by
      rw [←sum_const_nat (f:=fun _ => b) (s:=T \ G) (fun _ _ => rfl)]
      apply sum_le_sum
      intro D h
      obtain ⟨x,y⟩ := mem_sdiff.mp h
      exact Nat.le_of_not_ge (fun e => y (mem_filter.mpr ⟨x,e⟩))
    have comp : n-63 ≤ (T \ G).card := by rw [card_sdiff_of_subset gs,c];omega
    have := Nat.mul_le_mul_right b comp
    have := sum_sdiff (f:=fun D => (R \ D).card) gs
    omega
  obtain ⟨S,h,q⟩ := exists_subset_card_eq ge
  exact ⟨S,Subset.trans h gs,q,fun _ e => (mem_filter.mp (h e)).2⟩

public theorem lin_initial_cost (big : 6000 ≤ n) (pos : 3 ≤ z) :
    n*(2*((5*z-1)+(z+(5*z-1)))+1) < (n-63)*(23*z) := by
  have less := Nat.mul_le_mul_left n (show 2*((5*z-1)+(z+(5*z-1)))+1 ≤ 22*z by omega)
  apply lt_of_le_of_lt less
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

public theorem LBase.retain (p : LBase t r z F) (l : LDeck F A B C a n T)
    (k : LScale t z u n) (x : linRich t n z T X) (y : linRich t n z T Y)
    (sx : X.card=t) (sy : Y.card=t) (d : Disjoint X Y) :
    ∃ S : Finset (Finset α), S ⊆ T ∧ S.card=64 ∧ ∀ D ∈ S, ((X ∪ Y) \ D).card ≤ 23*z :=
  lin_retain l.count (linRich.total l.count x y sx sy d) (lin_initial_cost k.many p.positive)

#print axioms lin_retain
#print axioms lin_initial_cost
#print axioms LBase.retain

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_test_sum (T : Finset (Finset α))
    (lim : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b)
    (M : Finset α) (mr : Disjoint M R) :
    2*(∑ D ∈ T, (M ∩ D).card) + T.card*b ≤
       2*M.card + T.card*T.card*b := by
  induction T using Finset.induction_on generalizing M with
  | empty => simp
  | @insert A T na ih =>
    have li : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b :=
      fun D h E g ne => lim D (mem_insert_of_mem h) E (mem_insert_of_mem g) ne
    have low := ih li (M \ A) (Disjoint.mono_left sdiff_subset mr)
    have h : (∑ D ∈ T, (M ∩ D).card) ≤ ∑ D ∈ T, (((M \ A) ∩ D).card + b) := by
      apply sum_le_sum
      intro D hd
      have ne : A ≠ D := fun he => na (he.symm ▸ hd)
      have v := lim A (mem_insert_self _ _) D (mem_insert_of_mem hd) ne
      have l : M ∩ D ⊆ ((M \ A) ∩ D) ∪ ((A ∩ D) \ R) := by
        intro x e
        obtain ⟨m,d⟩ := mem_inter.mp e
        by_cases a : x ∈ A
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,d⟩,disjoint_left.mp mr m⟩)
        exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨m,a⟩,d⟩)
      have := card_le_card l
      have := card_union_le ((M \ A) ∩ D) ((A ∩ D) \ R)
      omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [sum_insert na,card_insert_of_notMem na]
    have := card_sdiff_add_card_inter M A
    have e : (T.card+1)*(T.card+1)*b = T.card*T.card*b+2*(T.card*b)+b := by ring
    rw [e,Nat.add_mul T.card 1]
    omega

public theorem lin_two_tests (c : T.card=64)
    (lim : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b)
    (mr : Disjoint M R) (budget : k*(M.card+2016*b) ≤ 63*t) :
    ∃ D ∈ T, ∃ E ∈ T, D ≠ E ∧ k*(M ∩ D).card ≤ t ∧ k*(M ∩ E).card ≤ t := by
  have sm : k*(∑ D ∈ T, (M ∩ D).card) ≤ 63*t := by
    have h := lin_test_sum T lim M mr
    rw [c] at h
    exact (Nat.mul_le_mul_left k (show (∑ D ∈ T, (M ∩ D).card) ≤ M.card+2016*b by omega)).trans budget
  let G := T.filter (fun D => k*(M ∩ D).card ≤ t)
  have gs : G ⊆ T := filter_subset _ _
  have ge : 1 < G.card := by
    by_contra ng
    have large : (T \ G).card*(t+1) ≤ ∑ D ∈ T \ G, k*(M ∩ D).card := by
      rw [←sum_const_nat (f:=fun _ => t+1) (s:=T \ G) (fun _ _ => rfl)]
      apply sum_le_sum
      intro D h
      obtain ⟨x,y⟩ := mem_sdiff.mp h
      have : ¬ k*(M ∩ D).card ≤ t := fun e => y (mem_filter.mpr ⟨x,e⟩)
      omega
    have good : 63 ≤ (T \ G).card := by rw [card_sdiff_of_subset gs,c];omega
    have := Nat.mul_le_mul_right (t+1) good
    have := sum_sdiff (f:=fun D => k*(M ∩ D).card) gs
    rw [mul_sum] at sm
    omega
  obtain ⟨D,d,E,e,ne⟩ := one_lt_card.mp ge
  exact ⟨D,gs d,E,gs e,ne,(mem_filter.mp d).2,(mem_filter.mp e).2⟩

#print axioms lin_test_sum
#print axioms lin_two_tests

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_cut (A B C : Finset α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have e : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x h
    simp only [mem_sdiff,mem_union] at h ⊢
    tauto
  exact (card_le_card e).trans (card_union_le _ _)

public theorem lin_miss (A B C : Finset α) :
    (A \ (B ∩ C)).card ≤ (A \ B).card + (A \ C).card := by
  have e : A \ (B ∩ C) ⊆ (A \ B) ∪ (A \ C) := by
    intro x h
    simp only [mem_sdiff,mem_union,mem_inter] at h ⊢
    tauto
  exact (card_le_card e).trans (card_union_le _ _)

public theorem lin_leak (R D U : Finset α) :
    ((D ∩ U) \ R).card + R.card ≤ (D ∩ U).card + (R \ D).card + (R \ U).card := by
  have := lin_miss R D U
  have := card_sdiff_add_card_inter R (D ∩ U)
  have he := card_sdiff_add_card_inter (D ∩ U) R
  rw [inter_comm _ R] at he
  omega

public theorem lin_share (R D U E : Finset α) :
    ((D ∩ E) \ R).card ≤ ((D ∩ U) \ R).card + ((D ∩ E) \ U).card := by
  have e : (D ∩ E) \ R ⊆ ((D ∩ U) \ R) ∪ ((D ∩ E) \ U) := by
    intro x h
    simp only [mem_sdiff,mem_union,mem_inter] at h ⊢
    tauto
  exact (card_le_card e).trans (card_union_le _ _)

public theorem LBase.hit_of_pair (p : LBase t r z F)
    (hd : D ∈ F) (he : E ∈ F) (sz : R.card=2*t)
    (miss : (R \ (D ∩ E)).card + z ≤ h) (leak : ((D ∩ E) \ R).card ≤ h) :
    ∀ H ∈ F, t ≤ (R ∩ H).card+h := by
  intro H hh
  have := card_sdiff_add_card_inter R H
  by_cases sm : (D ∩ E ∩ H).card ≤ t
  · have := p.gap hd he hh sm
    have := lin_cut R (D ∩ E) H
    omega
  have e : D ∩ E ∩ H ⊆ R ∩ H ∪ ((D ∩ E) \ R) := by
    intro x v; simp only [mem_inter,mem_union,mem_sdiff] at v ⊢;tauto
  have := (card_le_card e).trans (card_union_le _ _)
  omega

public structure LRow (t : ℕ) (F : Finset (Finset α)) (a b h : ℕ) (R : Finset α) : Prop where
  sz : R.card=2*t
  hit : ∀ H ∈ F, t ≤ (R ∩ H).card+h
  pool : ∃ T : Finset (Finset α), T ⊆ F ∧ T.card=64 ∧
    (∀ D ∈ T, (R \ D).card ≤ a) ∧
    (∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b)

public abbrev LMain (t z : ℕ) (F : Finset (Finset α)) :=
  LRow t F (488*z) (515*z) (630*z)

public structure LRoot (t z : ℕ) (F : Finset (Finset α)) (R X : Finset α) : Prop where
  row : LRow t F (23*z) (26*z) (47*z) R
  pick : ∀ M : Finset α, M.card ≤ 6*t → Disjoint M R →
    ∃ E ∈ F, (R \ E).card ≤ 23*z ∧ 8*(M ∩ E).card ≤ t ∧ (X ∩ E).card ≤ 24*z

public theorem LRoot.widen (g : LRoot t z F R X) : LMain t z F R := by
  obtain ⟨T,ts,c,m,l⟩ := g.row.pool
  refine ⟨g.row.sz,fun H h => ?_,T,ts,c,fun D e => ?_,fun D e E f ne => ?_⟩
  · have := g.row.hit H h;omega
  · have := m D e;omega
  · have := l D e E f ne;omega

#print axioms lin_cut
#print axioms lin_miss
#print axioms lin_leak
#print axioms lin_share
#print axioms LBase.hit_of_pair
#print axioms LRoot.widen

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem LBase.init_row (p : LBase t r z F)
    (g : LSeed t z F A B C a b d q)
    (l : LDeck F A B C a n T) (k : LScale t z u n)
    (y : linRich t n z T Y) (zz : linRich t n z T Z)
    (sy : Y.card=t) (sz : Z.card=t) (yz : Disjoint Y Z)
    (ru : Y ∪ Z ⊆ A ∪ B ∪ C)
    (xu : X ⊆ A ∪ B ∪ C) (xr : Disjoint X (Y ∪ Z)) :
    LRoot t z F (Y ∪ Z) X := by
  let R := Y ∪ Z
  let U := A ∪ B ∪ C
  have rc : R.card=2*t := by unfold R;rw [card_union_of_disjoint yz,sy,sz];omega
  have inU : (R \ U).card=0 := by rw [sdiff_eq_empty_iff_subset.mpr ru,card_empty]
  obtain ⟨S,st,sc,m⟩ := p.retain l k y zz sy sz yz
  change ∀ D ∈ S, (R \ D).card ≤ 23*z at m
  have leak : ∀ D ∈ S, ((D ∩ U) \ R).card ≤ 24*z := by
    intro D hd
    have e := p.inside g.toLTriple l (st hd)
    change (D ∩ U).card + _ + _ + _ ≤ _ at e
    have := g.qd
    have := lin_leak R D U
    have := m D hd
    omega
  have pair : ∀ D ∈ S, ∀ E ∈ S, D ≠ E → ((D ∩ E) \ R).card ≤ 26*z := by
    intro D hd E he ne
    have e := p.shared_outer g.toLTriple l (st hd) (st he) ne
    change ((D ∩ E) \ U).card ≤ _ at e
    have := g.small
    have := lin_share R D U E
    have := leak D hd
    omega
  have sf := Subset.trans st l.sub
  obtain ⟨D,hd,E,he,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have both : (R \ (D ∩ E)).card+z ≤ 47*z := by
    have := m D hd
    have := m E he
    have := lin_miss R D E
    omega
  have small : ((D ∩ E) \ R).card ≤ 47*z := by have := pair D hd E he ne;omega
  refine ⟨⟨rc,p.hit_of_pair (sf hd) (sf he) rc both small,S,sf,sc,m,pair⟩,?_⟩
  intro M mc mr
  obtain ⟨H,hh,_,_,_,x,_⟩ :=
    lin_two_tests (t:=t) (k:=8) sc pair mr (by have := p.room;omega)
  refine ⟨H,sf hh,m H hh,x,?_⟩
  have inc : X ∩ H ⊆ (H ∩ U) \ R := by
    intro v h
    obtain ⟨xv,hv⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,xu xv⟩,disjoint_left.mp xr xv⟩
  exact (card_le_card inc).trans (leak H hh)

public structure LTriangle (t z : ℕ) (F : Finset (Finset α)) (X Y Z : Finset α) : Prop where
  xc : X.card=t
  yc : Y.card=t
  zc : Z.card=t
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  ab : LRoot t z F (X ∪ Y) Z
  ac : LRoot t z F (X ∪ Z) Y
  bc : LRoot t z F (Y ∪ Z) X

#print axioms LBase.init_row

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem LBase.triangle (p : LBase t r z F) :
    ∃ X Y Z, LTriangle t z F X Y Z := by
  obtain ⟨A,B,C,a,b,d,q,u,g,scale,ub⟩ := tw_seed p
  obtain ⟨n,k⟩ := p.scale scale (by omega)
  have := g.aU
  have := g.bU
  have := g.dU
  have := g.small
  have := g.qd
  obtain ⟨T₁,l₁⟩ := p.deck g.toLTriple (by omega) (by omega) k.fit
  obtain ⟨T₂,l₂⟩ := p.deck g.swap.toLTriple (by omega) (by omega) k.fit
  obtain ⟨T₃,l₃⟩ := p.deck g.turn.swap.toLTriple (by omega) (by omega) k.fit
  obtain ⟨Z,hz,sz,z₁,z₂⟩ := p.place g l₁ l₂ k
  obtain ⟨Y,hy,sy,y₁,y₃⟩ := p.place g.turn l₁.turn l₃ k
  obtain ⟨X,hx,sx,x₂,x₃⟩ := p.place g.swap.turn l₂.turn l₃.turn k
  have xy := Disjoint.mono hx hy (lCell_disjoint A B C)
  have xz : Disjoint X Z := by
    rw [lCell_rev A B C] at hx
    exact Disjoint.mono hx hz (lCell_disjoint A C B)
  have yz : Disjoint Y Z := by
    rw [lCell_rev B A C] at hy
    rw [lCell_rev C A B] at hz
    exact Disjoint.mono hy hz (lCell_disjoint B C A)
  have xu := Subset.trans hx (lCell_sub A B C)
  have yu := Subset.trans hy (lCell_sub B A C)
  have zu := Subset.trans hz (lCell_sub C A B)
  rw [union_comm B A] at yu
  rw [union_assoc,union_comm C] at zu
  have r₁ := p.init_row g.toLSeed l₁ k y₁ z₁ sy sz yz (union_subset yu zu) xu
    (disjoint_union_right.mpr ⟨xy,xz⟩)
  have u₂ : A ∪ B ∪ C = B ∪ A ∪ C := by rw [union_comm A B]
  have u₃ : A ∪ B ∪ C = C ∪ A ∪ B := by rw [union_assoc C,union_comm C]
  have r₂ := p.init_row g.swap.toLSeed l₂ k x₂ z₂ sx sz xz
    (by rw [←u₂];exact union_subset xu zu) (X:=Y) (by rw [←u₂];exact yu)
    (disjoint_union_right.mpr ⟨xy.symm,yz⟩)
  have r₃ := p.init_row g.turn.swap.toLSeed l₃ k x₃ y₃ sx sy xy
    (by rw [←u₃];exact union_subset xu yu) (X:=Z) (by rw [←u₃];exact zu)
    (disjoint_union_right.mpr ⟨xz.symm,yz.symm⟩)
  exact ⟨X,Y,Z,sx,sy,sz,xy,xz,yz,r₃,r₂,r₁⟩

#print axioms LBase.triangle

end Nano.Delayed

/-! ## 4. Completing the two halves of any partition -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_half (pc : P.card=t)
    (aq : Disjoint Q A) (hit : t ≤ ((P ∪ Q) ∩ A).card+h) :
    (P \ A).card ≤ h := by
  have sub : (P ∪ Q) ∩ A ⊆ P ∩ A := by
    intro x h
    obtain ⟨e,a⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_union.mp e).resolve_right (disjoint_left.mp aq.symm a),a⟩
  have := card_le_card sub
  have := card_sdiff_add_card_inter P A
  omega

public theorem lin_cover (P Q A B : Finset α) :
    ((P ∪ Q) \ (A ∪ B)).card ≤ (P \ A).card+(Q \ B).card := by
  have e : (P ∪ Q) \ (A ∪ B) ⊆ (P \ A) ∪ (Q \ B) := by
    intro x v; simp only [mem_sdiff,mem_union] at v ⊢;tauto
  exact (card_le_card e).trans (card_union_le _ _)

public theorem lin_opposite (aq : Disjoint Q A) (bp : Disjoint P B) :
    Disjoint (A ∩ B) (P ∪ Q) := by
  apply disjoint_left.mpr
  intro x h e
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact (mem_union.mp e).elim (disjoint_left.mp bp.symm b) (disjoint_left.mp aq.symm a)

public structure LHalves (t z : ℕ) (F : Finset (Finset α)) (P Q A B C : Finset α)
    (a b d q : ℕ) : Prop extends LTriple t F A B C a b d q where
  pc : P.card=t
  qc : Q.card=t
  pq : Disjoint P Q
  aq : Disjoint Q A
  bp : Disjoint P B
  pa : (P \ A).card ≤ 47*z
  qb : (Q \ B).card ≤ 47*z
  rc : ((P ∪ Q) \ C).card ≤ 23*z
  sm : q ≤ t
  hit : ∀ H ∈ F, t ≤ ((P ∪ Q) ∩ H).card+47*z

public theorem LHalves.swap (g : LHalves t z F P Q A B C a b d q) :
    LHalves t z F Q P B A C b a d q :=
  ⟨g.toLTriple.swap,g.qc,g.pc,g.pq.symm,g.bp,g.aq,g.qb,g.pa,
    by rw [union_comm];exact g.rc,g.sm,by rw [union_comm];exact g.hit⟩

public theorem LHalves.pmiss (g : LHalves t z F P Q A B C a b d q) :
    (P \ (A ∩ C)).card ≤ 70*z := by
  have := lin_miss P A C
  have := g.pa
  have := g.rc
  have e : P \ C ⊆ (P ∪ Q) \ C := fun _ h =>
    mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have := card_le_card e
  omega

omit [DecidableEq α] in
public theorem LBase.short_edge (p : LBase t r z F) (h : A ∈ F) : A.card ≤ 6*t := by
  rw [p.size A h];have := p.room;have := p.shift;omega

public theorem LBase.halves (p : LBase t r z F)
    (root : LRoot t z F (P ∪ Q) X) (pc : P.card=t) (qc : Q.card=t) (pq : Disjoint P Q) :
    ∃ A B C a b d q, LHalves t z F P Q A B C a b d q := by
  obtain ⟨A,ha,aq⟩ := p.free Q qc.le
  obtain ⟨B,hb,bp⟩ := p.free P pc.le
  have pa := lin_half pc aq (root.row.hit A ha)
  have qb := lin_half qc bp (by rw [union_comm];exact root.row.hit B hb : t ≤ ((Q ∪ P) ∩ B).card+47*z)
  obtain ⟨C,hc,rc,w,_⟩ := root.pick (A ∩ B)
    ((card_le_card inter_subset_left).trans (p.short_edge ha)) (lin_opposite aq bp)
  have := p.low ha hb
  have := p.low ha hc
  have := p.low hb hc
  refine ⟨A,B,C,(B ∩ C).card-t,(A ∩ C).card-t,(A ∩ B).card-t,
    (A ∩ B ∩ C).card,⟨ha,hb,hc,by omega,by omega,by omega,rfl⟩,
    pc,qc,pq,aq,bp,pa,qb,rc,by omega,root.row.hit⟩

#print axioms lin_half
#print axioms lin_cover
#print axioms lin_opposite
#print axioms LHalves.swap
#print axioms LHalves.pmiss
#print axioms LBase.short_edge
#print axioms LBase.halves

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem LHalves.balance (g : LHalves t z F P Q A B C a b d q) :
    q ≤ b+70*z := by
  have dj : Disjoint (P ∩ (A ∩ C)) (A ∩ B ∩ C) := by
    exact disjoint_left.mpr fun _ u v =>
      disjoint_left.mp g.bp (mem_inter.mp u).1 (mem_inter.mp (mem_inter.mp v).1).2
  have s : P ∩ (A ∩ C) ∪ A ∩ B ∩ C ⊆ A ∩ C := by
    intro x h;simp only [mem_union,mem_inter] at h ⊢;tauto
  have e := card_le_card s
  rw [card_union_of_disjoint dj,g.triple,g.ac] at e
  have := card_sdiff_add_card_inter P (A ∩ C)
  have := g.pmiss
  have := g.pc
  omega

public theorem LBase.joint_bounds (p : LBase t r z F)
    (g : LHalves t z F P Q A B C a b d q) :
    q ≤ 118*z ∧ a ≤ 71*z ∧ b ≤ 71*z ∧ a+b ≤ z+q := by
  have sm : (A ∩ B ∩ C).card ≤ t := g.triple.le.trans g.sm
  have am := p.tri g.ha g.hb g.hc sm (s:=1) (fun _ x _ y => p.low x y)
  rw [g.triple,g.ac,g.bc] at am
  have small : (C ∩ A ∩ B).card ≤ t := by rw [inter_assoc,inter_comm C];exact sm
  have l := p.trace g.hc g.ha g.hb small
  have op := lin_opposite g.aq g.bp
  have dj : Disjoint (A ∩ B ∩ C) ((P ∪ Q) ∩ (C ∩ (A ∪ B))) :=
    Disjoint.mono inter_subset_left inter_subset_left op
  have rel : A ∩ B ∩ C ∪ ((P ∪ Q) ∩ (C ∩ (A ∪ B))) ⊆ C ∩ (A ∪ B) := by
    intro x h;simp only [mem_union,mem_inter] at h ⊢;tauto
  have e := (card_le_card rel).trans l
  rw [card_union_of_disjoint dj,g.triple] at e
  have c := card_sdiff_add_card_inter (P ∪ Q) (C ∩ (A ∪ B))
  rw [card_union_of_disjoint g.pq,g.pc,g.qc] at c
  have := lin_miss (P ∪ Q) C (A ∪ B)
  have := lin_cover P Q A B
  have := g.rc
  have := g.pa
  have := g.qb
  have := g.balance
  have := g.swap.balance
  omega

#print axioms LHalves.balance
#print axioms LBase.joint_bounds

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/-! A cut inside an intersection protects a prescribed part and
    caps both new pair sizes without carrying the old excess forward. -/

public theorem lc_reset (p : LBase t r z F)
    (ha : A ∈ F) (hc : C ∈ F) (ex : (A ∩ C).card ≤ 2*t)
    (pc : P.card=t) :
    ∃ B ∈ F, Disjoint (P ∩ (A ∩ C)) B ∧
      (A ∩ C ∩ B).card + t ≤ (A ∩ C).card ∧
      (B ∩ C).card ≤ t+z ∧ (A ∩ B).card ≤ t+z := by
  obtain ⟨U,sub,top,c⟩ := exists_subsuperset_card_eq
    (show P ∩ (A ∩ C) ⊆ A ∩ C from inter_subset_right)
    (show (P ∩ (A ∩ C)).card ≤ t from (card_le_card inter_subset_left).trans pc.le)
    ((Nat.le_succ t).trans (p.low ha hc))
  obtain ⟨B,hb,out⟩ := p.free _ c.le
  have sm := card_avoids top out
  have lim : (A ∩ C ∩ B).card ≤ t := by omega
  have one := p.tri ha hb hc
    (by rw [inter_assoc,inter_comm B C,←inter_assoc];exact lim)
    (s:=1) (fun _ h _ j => p.low h j)
  have two := p.tri hc hb ha
    (by rw [inter_comm _ A,←inter_assoc];exact lim)
    (s:=1) (fun _ h _ j => p.low h j)
  rw [inter_assoc A B,inter_comm B C,←inter_assoc] at one
  rw [inter_comm C A,inter_comm B A,inter_comm _ A,←inter_assoc] at two
  rw [inter_comm C B] at one
  exact ⟨B,hb,Disjoint.mono_left sub out,by omega,by omega,by omega⟩

public theorem lc_miss (pc : P.card=t)
    (hit : t ≤ ((P ∪ Q) ∩ D).card+h) :
    (P \ D).card ≤ h+(Q ∩ D).card := by
  rw [union_inter_distrib_right] at hit
  have := card_union_le (P ∩ D) (Q ∩ D)
  have := card_sdiff_add_card_inter P D
  omega

public theorem lc_align (out : Disjoint (P ∩ (A ∩ C)) B) :
    (P ∩ B).card ≤ (P \ A).card+(P \ C).card := by
  have sub : P ∩ B ⊆ P \ (A ∩ C) := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun v =>
      disjoint_left.mp out (mem_inter.mpr ⟨(mem_inter.mp h).1,v⟩) (mem_inter.mp h).2⟩
  exact (card_le_card sub).trans (lin_miss _ _ _)

public theorem lc_cut (P H C D : Finset α) :
    (P ∩ D).card ≤ (P \ H).card+(P \ C).card+(H ∩ C ∩ D).card := by
  have sub : P ∩ D ⊆ (P \ (H ∩ C)) ∪ (H ∩ C ∩ D) := by
    intro x h
    simp only [mem_sdiff,mem_inter,mem_union] at h ⊢
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := lin_miss P H C
  omega

#print axioms lc_reset
#print axioms lc_miss
#print axioms lc_align
#print axioms lc_cut

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public structure LCNormalized (t z : ℕ) (F : Finset (Finset α))
    (P Q A B C : Finset α) (a b d q u v : ℕ) : Prop
    extends LTriple t F A B C a b d q where
  pc : P.card=t
  qc : Q.card=t
  pq : Disjoint P Q
  aa : a ≤ z
  bb : b ≤ z
  dd : d ≤ z
  qq : q ≤ z
  pa : (P \ A).card ≤ u
  qb : (Q \ B).card ≤ v
  rc : ((P ∪ Q) \ C).card ≤ 23*z
  hit : ∀ H ∈ F, t ≤ ((P ∪ Q) ∩ H).card+47*z

public theorem LCNormalized.flip (g : LCNormalized t z F P Q A B C a b d q u v) :
    LCNormalized t z F Q P B A C b a d q v u :=
  ⟨g.toLTriple.swap,g.qc,g.pc,g.pq.symm,g.bb,g.aa,g.dd,g.qq,g.qb,g.pa,
    by rw [union_comm];exact g.rc,by rw [union_comm];exact g.hit⟩

public theorem lc_sub (P Q C : Finset α) :
    (P \ C).card ≤ ((P ∪ Q) \ C).card :=
  card_le_card fun _ h => mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

public theorem lc_reselect (p : LBase t r z F)
    (root : LRoot t z F (P ∪ Q) X) (pc : P.card=t) (qc : Q.card=t) (pq : Disjoint P Q) :
    ∃ A B C a b d q, LCNormalized t z F P Q A B C a b d q (188*z) (117*z) ∧
      (Q ∩ A).card ≤ 141*z ∧ (P ∩ B).card ≤ 70*z := by
  obtain ⟨H,K,C,i,j,k,l,g⟩ := p.halves root pc qc pq
  have room := p.room
  have hc := g.hc
  have rc := g.rc
  have small : (H ∩ C).card ≤ 2*t := by
    have := (p.joint_bounds g).2.2.1
    rw [g.ac];omega
  obtain ⟨B,hb,out,_,bc,_⟩ := lc_reset p g.ha hc small pc
  have pb : (P ∩ B).card ≤ 70*z := by
    have := lc_align out
    have := lc_sub P Q C
    have := g.pa
    omega
  have qb : (Q \ B).card ≤ 117*z :=
    (lc_miss qc (Q:=P) (D:=B) (by rw [union_comm];exact g.hit B hb) (h:=47*z)).trans
      (by omega)
  obtain ⟨A,ha,out',lim,ac,ba⟩ := lc_reset p hb hc (by omega) qc
  have ax : (Q ∩ A).card ≤ 141*z := by
    have := lc_align out'
    have r := lc_sub Q P C
    rw [union_comm] at r
    omega
  have pa := lc_miss pc (g.hit A ha)
  rw [inter_comm B A] at ba
  rw [inter_comm _ A,←inter_assoc] at lim
  have := p.low ha hb
  have := p.low hb hc
  have := p.low ha hc
  exact ⟨A,B,C,(B ∩ C).card-t,(A ∩ C).card-t,(A ∩ B).card-t,(A ∩ B ∩ C).card,
    ⟨⟨ha,hb,hc,by omega,by omega,by omega,rfl⟩,pc,qc,pq,by omega,by omega,
      by omega,by omega,by omega,qb,rc,g.hit⟩,ax,pb⟩

public theorem LCNormalized.half (g : LCNormalized t z F P Q A B C a b d q u v)
    {T : Finset (Finset α)} (l : LDeck F A B C a n T) (hD : D ∈ T) :
    (P \ D).card ≤ v+71*z := by
  have := lc_miss g.pc (g.hit D (l.sub hD))
  have := lc_cut Q B C D
  have := l.cut D hD
  have := g.aa
  have := g.qb
  have := g.rc
  have r := lc_sub Q P C
  rw [union_comm] at r
  omega

#print axioms LCNormalized.flip
#print axioms lc_sub
#print axioms lc_reselect
#print axioms LCNormalized.half

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' : Finset (Finset α)}

public theorem LCNormalized.cross (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (k : LScale t z z n)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T') :
    n*n*t ≤ (∑ x ∈ lCell C A B, lFreq T x * lFreq T' x) + n*n*(10*z) := by
  apply p.mixed g.toLTriple l l' k g.aa g.bb
  have := g.qq
  have := g.aa
  have := g.bb
  omega

public theorem LCNormalized.joint (g : LCNormalized t z F P Q A B C a b d q u v) :
    ((P ∪ Q) ∩ (A ∩ B)).card ≤ 24*z := by
  have sub : (P ∪ Q) ∩ (A ∩ B) ⊆ ((P ∪ Q) \ C) ∪ (A ∩ B ∩ C) := by
    intro x h
    simp only [mem_sdiff,mem_inter,mem_union] at h ⊢
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := g.triple
  have := g.qq
  have := g.rc
  omega

public theorem LCNormalized.holes (g : LCNormalized t z F P Q A B C a b d q u v) :
    ((P ∪ Q) \ (A ∪ B)).card ≤ 118*z := by
  have c := card_union_add_card_inter ((P ∪ Q) ∩ A) ((P ∪ Q) ∩ B)
  rw [←inter_union_distrib_left,show (P ∪ Q) ∩ A ∩ ((P ∪ Q) ∩ B)
       = (P ∪ Q) ∩ (A ∩ B) by ext x;simp only [mem_inter];tauto] at c
  have e := card_sdiff_add_card_inter (P ∪ Q) (A ∪ B)
  rw [card_union_of_disjoint g.pq,g.pc,g.qc] at e
  have := g.hit A g.ha
  have := g.hit B g.hb
  have := g.joint
  omega

public theorem LCNormalized.outside (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (l : LDeck F A B C a n T) (hD : D ∈ T) :
    ((D ∩ C) \ (P ∪ Q)).card ≤ 71*z := by
  have m : (B ∩ D ∩ C).card ≤ a := by
    rw [inter_assoc,inter_comm D C,←inter_assoc]
    exact l.cut D hD
  have e := p.tri g.hb (l.sub hD) g.hc (m.trans (by have := p.room;have := g.aa;omega))
    (s:=1) (fun _ x _ y => p.low x y)
  have i := card_sdiff_add_card_inter (P ∪ Q) D
  have y := lin_leak (P ∪ Q) D C
  have := g.hit D (l.sub hD)
  have := g.rc
  have := g.bc
  omega

public theorem LCNormalized.private_control (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (l : LDeck F A B C a n T) (hD : D ∈ T) :
    (D ∩ (C \ (A ∪ B))).card ≤ 189*z := by
  have sub : D ∩ (C \ (A ∪ B)) ⊆ ((D ∩ C) \ (P ∪ Q)) ∪ ((P ∪ Q) \ (A ∪ B)) := by
    intro x h
    simp only [mem_inter,mem_sdiff,mem_union] at h ⊢
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := g.holes
  have := g.outside p l hD
  omega

#print axioms LCNormalized.cross
#print axioms LCNormalized.joint
#print axioms LCNormalized.holes
#print axioms LCNormalized.outside
#print axioms LCNormalized.private_control

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/-! A common part may require padding. We preserve the first anchor
   and charge every removed point to the second anchor as well. -/

public structure LCPart (t z : ℕ) (P Q A B C L : Finset α) : Prop where
  clean : Disjoint L (P ∪ Q)
  sz : L.card=t
  sub : L ⊆ A ∪ B ∪ C
  loss : ((A ∩ B) \ L).card ≤ 24*z
  ma : (L \ A).card ≤ 24*z
  mb : (L \ B).card ≤ 24*z

public theorem LCPart.flip (s : LCPart t z P Q A B C L) : LCPart t z Q P B A C L :=
  ⟨by rw [union_comm];exact s.clean,s.sz,by rw [union_comm B A];exact s.sub,
     by rw [inter_comm];exact s.loss,s.mb,s.ma⟩

public theorem lc_pad (x : K ⊆ G) (f : t ≤ G.card) (e : t ≤ K.card+h) :
    ∃ L ⊆ G, L.card=t ∧ t ≤ (L ∩ K).card+h := by
  obtain ⟨W,w,c⟩ := exists_subset_card_eq (min_le_left K.card t)
  obtain ⟨L,u,s,sz⟩ := exists_subsuperset_card_eq (Subset.trans w x)
    (c.le.trans (min_le_right _ _)) f
  have := card_le_card (subset_inter u w)
  exact ⟨L,s,sz,by omega⟩

public theorem LCNormalized.part (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) :
    ∃ L, LCPart t z P Q A B C L ∧ L ⊆ A := by
  let R := P ∪ Q
  let K := (A ∩ B) \ R
  let G := A \ R
  have sub : K ⊆ G := by
    intro x h
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  have rc : R.card=2*t := by unfold R;rw [card_union_of_disjoint g.pq,g.pc,g.qc];omega
  have fit : t ≤ G.card := by
    have := card_le_card (show A ∩ R ⊆ R from inter_subset_right)
    have := card_sdiff_add_card_inter A R
    have := p.size A g.ha
    have := p.shift
    have := p.pos
    unfold G
    omega
  have lo : t+d ≤ K.card+24*z := by
    have x := card_sdiff_add_card_inter (A ∩ B) R
    rw [inter_comm _ R,g.ab] at x
    have y : (R ∩ (A ∩ B)).card ≤ 24*z := g.joint
    unfold K
    omega
  obtain ⟨L,s,sz,q⟩ := lc_pad sub fit (h:=24*z-d) (by have := g.dd;omega)
  have la : L ⊆ A := Subset.trans s sdiff_subset
  have vi : L ⊆ A ∪ B ∪ C := Subset.trans la (Subset.trans subset_union_left subset_union_left)
  have le : L ∩ K ⊆ L ∩ (A ∩ B) := inter_subset_inter Subset.rfl sdiff_subset
  have := card_le_card le
  have := card_le_card (Subset.trans le (show L ∩ (A ∩ B) ⊆ L ∩ B from
      inter_subset_inter Subset.rfl inter_subset_right))
  have := card_sdiff_add_card_inter L B
  have e := card_sdiff_add_card_inter (A ∩ B) L
  rw [inter_comm _ L,g.ab] at e
  have := g.dd
  refine ⟨L,⟨Disjoint.mono_left s sdiff_disjoint,sz,vi,by omega,?_,by omega⟩,la⟩
  rw [sdiff_eq_empty_iff_subset.mpr la,card_empty];omega

public theorem LCPart.row (s : LCPart t z P Q A B C L) (pc : P.card=t) : (P ∪ L).card=2*t := by
  rw [card_union_of_disjoint (disjoint_union_right.mp s.clean).1.symm,pc,s.sz];omega

public theorem LCPart.exterior (s : LCPart t z P Q A B C L)
    (rc : ((P ∪ Q) \ C).card ≤ 23*z) :
    ((P ∪ L) \ (A ∪ B ∪ C)).card ≤ 23*z := by
  have sub : (P ∪ L) \ (A ∪ B ∪ C) ⊆ (P ∪ Q) \ C := by
    intro x h
    obtain ⟨i,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_left _ ((mem_union.mp i).resolve_right (fun l => no (s.sub l))),
      fun c => no (mem_union_right _ c)⟩
  exact (card_le_card sub).trans rc

#print axioms LCPart.flip
#print axioms lc_pad
#print axioms LCNormalized.part
#print axioms LCPart.row
#print axioms LCPart.exterior

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' : Finset (Finset α)}

public theorem LCNormalized.cost (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L)
    (l : LDeck F A B C a n T) (hD : D ∈ T) :
    ((P ∪ L) \ D).card + (lCell C A B ∩ D).card ≤ t+(v+284*z) := by
  have e : (lCell C A B ∩ D) \ L ⊆ (D ∩ (C \ (A ∪ B))) ∪ ((A ∩ B) \ L) := by
    intro x h
    simp only [lCell,mem_inter,mem_union,mem_sdiff] at h ⊢
    tauto
  have := (card_le_card e).trans (card_union_le _ _)
  have f : (lCell C A B ∩ D) ∩ L ⊆ L ∩ D :=
    fun _ e => mem_inter.mpr ⟨(mem_inter.mp e).2,(mem_inter.mp (mem_inter.mp e).1).2⟩
  have := card_le_card f
  have := card_sdiff_add_card_inter (lCell C A B ∩ D) L
  have := card_sdiff_add_card_inter L D
  have w := lin_cover P L D D
  rw [union_self] at w
  have := g.private_control p l hD
  have := g.half l hD
  have := s.loss
  have := s.sz
  omega

public theorem LCNormalized.average (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L) (k : LScale t z z n)
    (l : LDeck F A B C a n T) (l' : LDeck F B A C b n T') :
    (∑ D ∈ T, ((P ∪ L) \ D).card) ≤ n*(v+294*z) := by
  have e := g.cross p k l l'
  have f := lin_take_first l'.count (by have := k.many;omega) e
  have lim : (∑ D ∈ T, (((P ∪ L) \ D).card+(lCell C A B ∩ D).card)) ≤ n*(t+(v+284*z)) := by
    have e := sum_le_card_nsmul T (fun D => ((P ∪ L) \ D).card+(lCell C A B ∩ D).card)
      (t+(v+284*z)) (fun _ h => g.cost p s l h)
    rwa [l.count,nsmul_eq_mul] at e
  rw [sum_add_distrib,lFreq_sum] at lim
  have eq : n*(t+(v+284*z))+n*(10*z)=n*t+n*(v+294*z) := by ring
  omega

public theorem lc_retain (big : 6000 ≤ n) (pos : 3 ≤ z) (sv : v ≤ 188*z) :
    n*(v+294*z) < (n-63)*(v+300*z) := by
  have nz : 63*(v+300*z) < n*(6*z) := by
    have := Nat.mul_le_mul_right (6*z) big
    omega
  have eq : (n-63)*(v+300*z)+63*(v+300*z)=n*(v+294*z)+n*(6*z) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 63 ≤ n)]
    ring
  omega

#print axioms LCNormalized.cost
#print axioms LCNormalized.average
#print axioms lc_retain

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' : Finset (Finset α)}

public theorem LCNormalized.leak (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L)
    (l : LDeck F A B C a n T) (hD : D ∈ T)
    (near : ((P ∪ L) \ D).card ≤ v+300*z) (sv : v ≤ 188*z) :
    ((D ∩ (A ∪ B ∪ C)) \ (P ∪ L)).card ≤ 513*z := by
  have := s.exterior g.rc
  have := s.row g.pc
  have := lin_leak (P ∪ L) D (A ∪ B ∪ C)
  have := p.inside g.toLTriple l hD
  have := g.qq
  omega

public theorem LCNormalized.pair (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L)
    (l : LDeck F A B C a n T) (hD : D ∈ T) (hE : E ∈ T) (ne : D ≠ E)
    (near : ((P ∪ L) \ D).card ≤ v+300*z) (sv : v ≤ 188*z) :
    ((D ∩ E) \ (P ∪ L)).card ≤ 515*z := by
  have := g.leak p s l hD near sv
  have := p.shared_outer g.toLTriple l hD hE ne
  have := lin_share (P ∪ L) D (A ∪ B ∪ C) E
  have := g.aa
  omega

public theorem LCNormalized.transfer (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L)
    (l : LDeck F A B C a n T) (hD : D ∈ T)
    (near : ((P ∪ L) \ D).card ≤ v+300*z) (sv : v ≤ 188*z) (uv : u+v ≤ 305*z) :
    ∀ H ∈ F, t ≤ ((P ∪ L) ∩ H).card + 630*z := by
  apply p.hit_of_pair (l.sub hD) g.ha (s.row g.pc)
  · have j := lin_cover P L A A
    rw [union_self] at j
    have := g.pa
    have := s.ma
    have := lin_miss (P ∪ L) D A
    omega
  have rel : (D ∩ A) \ (P ∪ L) ⊆ (D ∩ (A ∪ B ∪ C)) \ (P ∪ L) := by
    intro x e
    simp only [mem_sdiff,mem_inter,mem_union] at e ⊢
    tauto
  exact (card_le_card rel).trans ((g.leak p s l hD near sv).trans (by omega))

public theorem LCNormalized.make (g : LCNormalized t z F P Q A B C a b d q u v)
    (p : LBase t r z F) (s : LCPart t z P Q A B C L)
    (sv : v ≤ 188*z) (uv : u+v ≤ 305*z) : LMain t z F (P ∪ L) := by
  obtain ⟨n,k⟩ := p.scale (u:=z) (by omega) (by omega)
  have qq : q ≤ 2*z := g.qq.trans (by omega)
  obtain ⟨T,l⟩ := p.deck g.toLTriple qq g.aa k.fit
  obtain ⟨T',l'⟩ := p.deck g.toLTriple.swap qq g.bb k.fit
  have avg := g.average p s k l l'
  obtain ⟨S,st,sc,m⟩ := lin_retain l.count avg (lc_retain k.many p.positive sv)
  obtain ⟨D,h⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨s.row g.pc,g.transfer p s l (st h) (m D h) sv uv,S,Subset.trans st l.sub,sc,?_,?_⟩
  · intro E e
    have := m E e
    omega
  intro I i J j ne
  exact g.pair p s l (st i) (st j) ne (m I i) sv

public theorem lc_complete (p : LBase t r z F)
    (root : LRoot t z F (P ∪ Q) X) (pc : P.card=t) (qc : Q.card=t) (pq : Disjoint P Q) :
    ∃ L, L.card=t ∧ Disjoint L (P ∪ Q) ∧ LMain t z F (P ∪ L) ∧ LMain t z F (Q ∪ L) ∧
      ∃ A ∈ F, (Q ∩ A).card ≤ 141*z ∧ L ⊆ A ∧ (P \ A).card ≤ 188*z := by
  obtain ⟨A,B,C,a,b,d,q,g,qa,_⟩ := lc_reselect p root pc qc pq
  obtain ⟨L,s,la⟩ := g.part p
  exact ⟨L,s.sz,s.clean,g.make p s (by omega) (by omega),
    g.flip.make p s.flip (by omega) (by omega),A,g.ha,qa,la,g.pa⟩

#print axioms LCNormalized.leak
#print axioms LCNormalized.pair
#print axioms LCNormalized.transfer
#print axioms LCNormalized.make
#print axioms lc_complete

end Nano.Delayed

/-! ## 5. Nested exchanges and the small-loss lemma -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop}

/-!
Two nested exchange sizes in the three-coordinate geometry of
Davis et al., SPLIT-SYMMETRY.md (d48bc0af9). The completion used
for a test is allowed to be any witness. No choices are canonical.
-/
public structure LCut (t : ℕ) (W : Finset α → Prop) (X Y I J L : Finset α) : Prop where
  ix : I ⊆ X
  jy : J ⊆ Y
  same : I.card = J.card
  unit : L.card = t
  clean : Disjoint L (X ∪ Y)
  first : W ((X \ I) ∪ J ∪ L)
  second : W (I ∪ (Y \ J) ∪ L)

public theorem LCut.flip (a : LCut t W X Y I J L) : LCut t W Y X J I L where
  ix := a.jy
  jy := a.ix
  same := a.same.symm
  unit := a.unit
  clean := by rw [union_comm]; exact a.clean
  first := by rw [union_comm (Y \ J)]; exact a.second
  second := by rw [union_comm J]; exact a.first

public structure LFull (t : ℕ) (W : Finset α → Prop) (X Y : Finset α) : Prop where
  base : W (X ∪ Y)
  cut : ∀ {I J : Finset α}, I ⊆ X → J ⊆ Y → I.card = J.card →
    ∃ L, LCut t W X Y I J L

public theorem LFull.flip (a : LFull t W X Y) : LFull t W Y X where
  base := by rw [union_comm]; exact a.base
  cut := by
    intro I J i j eq
    obtain ⟨L,hL⟩ := a.cut j i eq.symm
    exact ⟨L,hL.flip⟩

public structure LFrame (t η : ℕ) (W : Finset α → Prop) (X Y Z : Finset α) : Prop where
  xc : X.card = t
  yc : Y.card = t
  zc : Z.card = t
  xy : Disjoint X Y
  yz : Disjoint Y Z
  xz : Disjoint X Z
  ab : LFull t W X Y
  bc : LFull t W Y Z
  ac : LFull t W X Z
  meet : ∀ {H K}, W H → W K → t ≤ (H ∩ K).card + η

public theorem LFrame.swap (a : LFrame t η W X Y Z) : LFrame t η W Y X Z :=
  ⟨a.yc,a.xc,a.zc,a.xy.symm,a.xz,a.yz,a.ab.flip,a.ac,a.bc,fun g h => a.meet g h⟩

public theorem LFrame.turn (a : LFrame t η W X Y Z) : LFrame t η W X Z Y :=
  ⟨a.xc,a.zc,a.yc,a.xz,a.yz.symm,a.xy,a.ac,a.bc.flip,a.ab,fun g h => a.meet g h⟩

public theorem LCut.left_free (a : LCut t W X Y I J L) : Disjoint L X :=
  (disjoint_union_right.mp a.clean).1

public theorem LCut.right_free (a : LCut t W X Y I J L) : Disjoint L Y :=
  (disjoint_union_right.mp a.clean).2

public theorem LFrame.loss (f : LFrame t η W X Y Z) (c : LCut t W X Y I J L) :
    (Z \ L).card ≤ J.card + η := by
  have cov : ((X \ I) ∪ J ∪ L) ∩ (Y ∪ Z) ⊆ J ∪ (Z ∩ L) := by
    intro x h
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    rcases mem_union.mp h1 with g|g
    · rcases mem_union.mp g with p|p
      · exact False.elim (disjoint_left.mp (disjoint_union_right.mpr ⟨f.xy,f.xz⟩)
          (mem_sdiff.mp p).1 h2)
      · exact mem_union_left _ p
    · rcases mem_union.mp h2 with z|z
      · exact False.elim (disjoint_left.mp c.right_free g z)
      exact mem_union_right _ (mem_inter.mpr ⟨z,g⟩)
  have := f.meet c.first f.bc.base
  have := card_le_card cov
  have := card_union_le J (Z ∩ L)
  have := card_sdiff_add_card_inter Z L
  have := f.zc
  omega

#print axioms LCut.flip
#print axioms LFull.flip
#print axioms LFrame.swap
#print axioms LFrame.turn
#print axioms LCut.left_free
#print axioms LCut.right_free
#print axioms LFrame.loss

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop}

public theorem lin_trim (X I H : Finset α) (ix : I ⊆ X) :
    ((X \ I) ∩ H).card + (I ∩ H).card = (X ∩ H).card := by
  have dj : Disjoint ((X \ I) ∩ H) (I ∩ H) :=
    Disjoint.mono inter_subset_left inter_subset_left sdiff_disjoint
  have e : (X \ I) ∩ H ∪ I ∩ H = X ∩ H := by
    rw [←union_inter_distrib_right,sdiff_union_of_subset ix]
  rw [←card_union_of_disjoint dj,e]

public theorem lin_cut_rest (j : J ⊆ Y) (M : Finset α) :
    ((Y \ J) ∩ M).card + (Y \ M).card + J.card =
      Y.card + (J ∩ (Y \ M)).card := by
  have a : (Y \ J) ∩ M = (Y ∩ M) \ J := by
    ext x; simp only [mem_sdiff,mem_inter];tauto
  have b : J ∩ (Y \ M) = J \ M := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,j p.1,p.2⟩⟩
  have d : Y ∩ M ∩ J = J ∩ M := by
    ext x
    simp only [mem_inter]
    exact ⟨fun p => ⟨p.2,p.1.2⟩, fun p => ⟨⟨j p.1,p.2⟩,p.1⟩⟩
  have h := card_sdiff_add_card_inter (Y ∩ M) J
  rw [d] at h
  rw [a,b]
  have := card_sdiff_add_card_inter Y M
  have := card_sdiff_add_card_inter J M
  omega

public theorem LFrame.cross (f : LFrame t η W X Y Z)
    (c : LCut t W X Y I J L) (d : LCut t W X Z K N M) :
    (I ∪ (Y \ J) ∪ L) ∩ ((X \ K) ∪ N ∪ M) ⊆
       (I \ K) ∪ ((Y \ J) ∩ M) ∪ (N ∩ L) ∪ (L ∩ M) := by
  intro x h
  obtain ⟨u,v⟩ := mem_inter.mp h
  simp only [mem_union] at u v ⊢
  rcases u with (i|y)|l
  · rcases v with (p|n)|m
    · exact .inl (.inl (.inl (mem_sdiff.mpr ⟨i,(mem_sdiff.mp p).2⟩)))
    · exact False.elim (disjoint_left.mp f.xz (c.ix i) (d.jy n))
    exact False.elim (disjoint_left.mp d.left_free m (c.ix i))
  · rcases v with (p|n)|m
    · exact False.elim (disjoint_left.mp f.xy (mem_sdiff.mp p).1 (mem_sdiff.mp y).1)
    · exact False.elim (disjoint_left.mp f.yz (mem_sdiff.mp y).1 (d.jy n))
    exact .inl (.inl (.inr (mem_inter.mpr ⟨y,m⟩)))
  · rcases v with (p|n)|m
    · exact False.elim (disjoint_left.mp c.left_free l (mem_sdiff.mp p).1)
    · exact .inl (.inr (mem_inter.mpr ⟨n,l⟩))
    exact .inr (mem_inter.mpr ⟨l,m⟩)

public theorem LFrame.outside (f : LFrame t η W X Y Z)
    (c : LCut t W X Y I J L) (d : LCut t W X Z K N M) :
    (L ∩ M).card ≤ (Y \ M).card := by
  have sub : L ∩ M ⊆ M \ Y := by
    intro x h
    obtain ⟨p,q⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨q,disjoint_left.mp c.right_free p⟩
  have := card_le_card sub
  have := card_sdiff_add_card_inter Y M
  have e := card_sdiff_add_card_inter M Y
  rw [inter_comm M] at e
  have := f.yc
  have := d.unit
  omega

public theorem LFrame.nested (f : LFrame t η W X Y Z)
    (c : LCut t W X Y I J L) (d : LCut t W X Z K N M) (ki : K ⊆ I) :
    (N ∩ (Z \ L)).card ≤ (J ∩ (Y \ M)).card + η ∧
    (N ∩ (Z \ L)).card + (Y \ M).card ≤ (J ∩ (Y \ M)).card + (Z \ L).card + η := by
  have id : N ∩ (Z \ L) = N \ L := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,p.2.2⟩, fun p => ⟨p.1,d.jy p.1,p.2⟩⟩
  have := f.meet c.second d.first
  have := card_le_card (f.cross c d)
  have := card_union_le ((I \ K) ∪ ((Y \ J) ∩ M) ∪ (N ∩ L)) (L ∩ M)
  have := card_union_le ((I \ K) ∪ ((Y \ J) ∩ M)) (N ∩ L)
  have := card_union_le (I \ K) ((Y \ J) ∩ M)
  have := f.outside c d
  have out := f.turn.outside d c
  rw [inter_comm M] at out
  have := lin_cut_rest c.jy M
  have := f.yc
  have := c.same
  have := d.same
  have := card_sdiff_add_card_inter N L
  have := card_sdiff_of_subset ki
  have := card_le_card ki
  rw [id]
  omega

public theorem LFrame.matching (f : LFrame t η W X Y Z)
    (c : LCut t W X Y I J L) (d : LCut t W X Z I N M) :
    (N ∩ (Z \ L)).card ≤ (J ∩ (Y \ M)).card + η :=
  (f.nested c d Subset.rfl).1

#print axioms lin_trim
#print axioms lin_cut_rest
#print axioms LFrame.cross
#print axioms LFrame.outside
#print axioms LFrame.nested
#print axioms LFrame.matching

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop}

public theorem lin_add_inside (U A B : Finset α) :
    (U ∩ A).card + (U ∩ B).card = (U ∩ (A ∪ B)).card + (U ∩ (A ∩ B)).card := by
  have hh : U ∩ A ∩ (U ∩ B) = U ∩ (A ∩ B) := by
    ext x; simp only [mem_inter];tauto
  rw [inter_union_distrib_left,←hh,card_union_add_card_inter]

public theorem lin_inside (U A B : Finset α) :
    (U ∩ A).card + (U ∩ B).card ≤ U.card + (A ∩ B).card := by
  rw [lin_add_inside]
  exact Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_right)

public theorem lin_select (az : A ⊆ Z) (sz : n ≤ Z.card) :
    ∃ B ⊆ Z, B.card = n ∧ min n A.card ≤ (B ∩ A).card := by
  by_cases sm : A.card ≤ n
  · obtain ⟨B,h,g,e⟩ := exists_subsuperset_card_eq az sm sz
    refine ⟨B,g,e,?_⟩
    rw [inter_eq_right.mpr h]
    exact min_le_right _ _
  obtain ⟨B,h,g⟩ := exists_subset_card_eq (show n ≤ A.card by omega)
  refine ⟨B,Subset.trans h az,g,?_⟩
  rw [inter_eq_left.mpr h,g]
  exact min_le_left _ _

public theorem lin_two (sz : 2*b ≤ Z.card) :
    ∃ I J, I ⊆ Z ∧ J ⊆ Z ∧ I.card = b ∧ J.card = b ∧ Disjoint I J := by
  obtain ⟨I,i,ci⟩ := exists_subset_card_eq (show b ≤ Z.card by omega)
  obtain ⟨J,j,cj⟩ := exists_subset_card_eq (show b ≤ (Z \ I).card by
    rw [card_sdiff_of_subset i,ci];omega)
  exact ⟨I,J,i,Subset.trans j sdiff_subset,ci,cj,
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (j k)).2 h⟩

public theorem lin_cap_remove (A B : Finset α) :
    A.card ≤ (A \ B).card + B.card := by
  have := card_sdiff_add_card_inter A B
  have := card_le_card (show A ∩ B ⊆ B from inter_subset_right)
  omega

/- Complementing both masks merely interchanges the two chosen rows. -/
public theorem lc_reverse (f : LFrame t η W X Y Z) (u : LCut t W X Y I J L) :
    LCut t W X Y (X \ I) (Y \ J) L := by
  have xi : X \ (X \ I) = I := by
    ext x
    simp only [mem_sdiff]
    have := fun h : x ∈ I => u.ix h
    tauto
  have yj : Y \ (Y \ J) = J := by
    ext y
    simp only [mem_sdiff]
    have := fun h : y ∈ J => u.jy h
    tauto
  refine ⟨sdiff_subset,sdiff_subset,?_,u.unit,u.clean,?_,?_⟩
  · rw [card_sdiff_of_subset u.ix,card_sdiff_of_subset u.jy,f.xc,f.yc,u.same]
  · rw [xi]
    exact u.second
  · rw [yj]
    exact u.first

public theorem lc_opposite (f : LFrame t η W X Y Z)
    (u : LCut t W X Y I J L) (v : LCut t W X Z K N M) (out : Disjoint K I) :
    (N ∩ (Z \ L)).card + (J ∩ (Y \ M)).card ≤ (Y \ M).card + η ∧
    (N ∩ (Z \ L)).card + (J ∩ (Y \ M)).card ≤ (Z \ L).card + η := by
  have k : K ⊆ X \ I :=
    fun _ h => mem_sdiff.mpr ⟨v.ix h,disjoint_left.mp out h⟩
  obtain ⟨a,b⟩ := f.nested (lc_reverse f u) v k
  have c := lin_trim Y J (Y \ M) u.jy
  rw [inter_eq_right.mpr (show Y \ M ⊆ Y from sdiff_subset)] at c
  constructor <;> omega

#print axioms lin_add_inside
#print axioms lin_inside
#print axioms lin_select
#print axioms lin_two
#print axioms lin_cap_remove
#print axioms lc_reverse
#print axioms lc_opposite

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/- H is kept, K is only padding. Once H and M are known, the test
   returning T can be made before choosing P. -/
public theorem lc_late_pick (f : LFrame t η W X Y Z)
    (u : LCut t W X Y I J L) (ux : U ⊆ X) (out : Disjoint U I)
    (kj : K ⊆ J) (c : LCut t W X Y U (H ∪ K) G)
    (hy : H ⊆ Y) (hc : H.card=b) (mc : M.card=b) (ml : M ⊆ Z \ L)
    (many : b ≤ (M ∩ (Z \ G)).card + η)
    (space : 2*b+η ≤ U.card) : b ≤ 5*η := by
  have mz := Subset.trans ml (show Z \ L ⊆ Z from sdiff_subset)
  obtain ⟨T,w⟩ := f.bc.cut hy mz (hc.trans mc.symm)
  have size := f.swap.turn.loss w
  obtain ⟨P,pu,pc⟩ := exists_subset_card_eq
    (show b ≤ (U \ (X \ T)).card by have := lin_cap_remove U (X \ T);omega)
  have su : P ⊆ U := Subset.trans pu sdiff_subset
  have none : Disjoint P (X \ T) := Disjoint.mono_left pu sdiff_disjoint
  obtain ⟨A,a⟩ := f.ac.cut (Subset.trans su ux) mz (pc.trans mc.symm)
  have lh := f.turn.swap.matching a.flip w.flip
  rw [disjoint_iff_inter_eq_empty.mp none,card_empty] at lh
  have jk := (lc_opposite f u a (Disjoint.mono_left su out)).1
  rw [inter_eq_left.mpr ml] at jk
  have := f.turn.loss a
  have := (f.nested c a su).1
  have := card_le_card (inter_subset_inter kj (Subset.rfl : Y \ A ⊆ Y \ A))
  have s := card_union_le (H ∩ (Y \ A)) (K ∩ (Y \ A))
  rw [←union_inter_distrib_right] at s
  omega

public theorem lc_late (f : LFrame t η W X Y Z) (u : LCut t W X Y I J L)
    (big : 6*η+1 ≤ I.card) (room : I.card+(11*η+2) ≤ t) :
    (Z \ L).card ≤ 11*η+1 := by
  by_contra ng
  let b := 5*η+1
  let k := 11*η+2
  obtain ⟨U,un,uc⟩ := exists_subset_card_eq
    (show k ≤ (X \ I).card by rw [card_sdiff_of_subset u.ix,f.xc];unfold k;omega)
  have ux : U ⊆ X := Subset.trans un sdiff_subset
  have out : Disjoint U I := Disjoint.mono_left un sdiff_disjoint
  obtain ⟨V,vl,vc⟩ := exists_subset_card_eq (show k ≤ (Z \ L).card by unfold k;omega)
  obtain ⟨R,a⟩ := f.ac.cut ux (Subset.trans vl sdiff_subset) (uc.trans vc.symm)
  have op := (lc_opposite f u a out).1
  rw [inter_eq_left.mpr vl,inter_comm J] at op
  have := card_sdiff_add_card_inter (Y \ R) J
  obtain ⟨H,hr,hc⟩ := exists_subset_card_eq
    (show b ≤ ((Y \ R) \ J).card by unfold b k at *;omega)
  have hy : H ⊆ Y := Subset.trans hr (Subset.trans sdiff_subset sdiff_subset)
  obtain ⟨K,kj,kc⟩ := exists_subset_card_eq
    (show k-b ≤ J.card by have := u.same;unfold b k;omega)
  have hk : Disjoint H K := Disjoint.mono hr kj sdiff_disjoint
  have eq : U.card = (H ∪ K).card := by
    rw [card_union_of_disjoint hk];unfold b k at *;omega
  obtain ⟨G,c⟩ := f.ab.cut ux (union_subset hy (Subset.trans kj u.jy)) eq
  have := f.turn.matching a c
  have := card_le_card (show H ⊆ (H ∪ K) ∩ (Y \ R) from
    subset_inter subset_union_left (Subset.trans hr sdiff_subset))
  obtain ⟨M,mv,mc,hit⟩ := lin_select
    (show V ∩ (Z \ G) ⊆ V from inter_subset_left) (show b ≤ V.card by unfold b k at *;omega)
  rw [←inter_assoc,inter_eq_left.mpr mv] at hit
  have many : b ≤ (M ∩ (Z \ G)).card + η := by omega
  have space : 2*b+η ≤ U.card := by unfold b k at *;omega
  have := lc_late_pick f u ux out kj c hy hc mc (Subset.trans mv vl) many space
  unfold b at *
  omega

#print axioms lc_late_pick
#print axioms lc_late

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lc_late_join (f : LFrame t η W X Y Z)
    (u : LCut t W X Y I J L) (v : LCut t W X Y K J M) (ki : Disjoint K I)
    (big : 13*η+2 ≤ I.card) (sm : 2*I.card ≤ t) :
    ((Z \ L) ∪ (Z \ M)).card ≤ I.card := by
  have sub : (Z \ L) ∪ (Z \ M) ⊆ Z := union_subset sdiff_subset sdiff_subset
  obtain ⟨N,nz,nc,y⟩ := lin_select sub (show I.card ≤ Z.card by rw [f.zc];omega)
  obtain ⟨H,d⟩ := f.bc.cut u.jy nz (u.same.symm.trans nc.symm)
  have := f.swap.matching u.flip d
  have := f.swap.matching v.flip d
  have := u.same
  have := lc_late f.swap.turn d (by omega) (by omega)
  have q := lin_inside (X \ H) K I
  rw [inter_comm _ K,inter_comm _ I,disjoint_iff_inter_eq_empty.mp ki,card_empty] at q
  have := lin_add_inside N (Z \ L) (Z \ M)
  omega

public theorem lc_late_close (f : LFrame t η W X Y Z) (u : LCut t W X Y I J L)
    (big : 13*η+2 ≤ I.card) (sm : 2*I.card ≤ t) :
    (Z \ L).card ≤ 2*η := by
  have := f.xc
  obtain ⟨K,k,ck⟩ := exists_subset_card_eq
    (show I.card ≤ (X \ I).card by rw [card_sdiff_of_subset u.ix];omega)
  have ki : Disjoint K I := disjoint_left.mpr fun _ h => (mem_sdiff.mp (k h)).2
  obtain ⟨M,v⟩ := f.ab.cut (Subset.trans k sdiff_subset) u.jy (ck.trans u.same)
  have size := lc_late_join f u v ki big sm
  have sub : (Z \ L) ∪ (Z \ M) ⊆ Z := union_subset sdiff_subset sdiff_subset
  obtain ⟨N,g,nz,nc⟩ := exists_subsuperset_card_eq sub size (by rw [f.zc];omega)
  obtain ⟨H,d⟩ := f.bc.cut u.jy nz (u.same.symm.trans nc.symm)
  have l := f.swap.nested u.flip d Subset.rfl
  have m := f.swap.nested v.flip d Subset.rfl
  have e := l.1
  have j := m.2
  rw [inter_eq_right.mpr (Subset.trans subset_union_left g)] at e
  rw [inter_eq_right.mpr (Subset.trans subset_union_right g)] at j
  have q := lin_inside (X \ H) K I
  rw [inter_comm _ K,inter_comm _ I,disjoint_iff_inter_eq_empty.mp ki,card_empty] at q
  omega

public theorem lc_late_medium (f : LFrame t η W X Y Z)
    (u : LCut t W X Y I J L) (room : 26*η+4 ≤ t) (sm : 2*I.card ≤ t) :
    (Z \ L).card ≤ 3*η := by
  obtain ⟨K,k,kc⟩ := exists_subset_card_eq
    (show t / 2 ≤ (X \ I).card by rw [card_sdiff_of_subset u.ix,f.xc];omega)
  obtain ⟨N,nz,nc,hit⟩ := lin_select
    (show Z \ L ⊆ Z from sdiff_subset) (show t / 2 ≤ Z.card by rw [f.zc];omega)
  obtain ⟨M,v⟩ := f.ac.cut (Subset.trans k sdiff_subset) nz (kc.trans nc.symm)
  have out : Disjoint K I := disjoint_left.mpr fun _ h => (mem_sdiff.mp (k h)).2
  have := (lc_opposite f u v out).1
  have := lc_late_close f.turn v (by omega) (by omega)
  omega

public theorem lc_late_scale (f : LFrame t η W X Y Z) (u : LCut t W X Y I J L)
    (room : 26*η+4 ≤ t) (big : 6*η ≤ I.card) (sm : 2*I.card ≤ t) :
    (Z \ L).card ≤ 2*η := by
  have := f.xc
  obtain ⟨K,k,ck⟩ := exists_subset_card_eq
    (show I.card ≤ (X \ I).card by rw [card_sdiff_of_subset u.ix];omega)
  have ki : Disjoint K I := disjoint_left.mpr fun _ h => (mem_sdiff.mp (k h)).2
  obtain ⟨M,v⟩ := f.ab.cut (Subset.trans k sdiff_subset) u.jy (ck.trans u.same)
  have size : ((Z \ L) ∪ (Z \ M)).card ≤ I.card := by
    have := lc_late_medium f u room sm
    have := lc_late_medium f v room (by omega)
    have := card_union_le (Z \ L) (Z \ M)
    omega
  have sub : (Z \ L) ∪ (Z \ M) ⊆ Z := union_subset sdiff_subset sdiff_subset
  obtain ⟨N,g,nz,nc⟩ := exists_subsuperset_card_eq sub size (by rw [f.zc];omega)
  obtain ⟨H,d⟩ := f.bc.cut u.jy nz (u.same.symm.trans nc.symm)
  have l := f.swap.nested u.flip d Subset.rfl
  have m := f.swap.nested v.flip d Subset.rfl
  have e := l.1
  have j := m.2
  rw [inter_eq_right.mpr (Subset.trans subset_union_left g)] at e
  rw [inter_eq_right.mpr (Subset.trans subset_union_right g)] at j
  have q := lin_inside (X \ H) K I
  rw [inter_comm _ K,inter_comm _ I,disjoint_iff_inter_eq_empty.mp ki,card_empty] at q
  omega

#print axioms lc_late_join
#print axioms lc_late_close
#print axioms lc_late_medium
#print axioms lc_late_scale

end Nano.Delayed

/-! ## 6. Adaptive comparison of rows -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

/- The exterior test is chosen before the avoiding edges. Two groups of
   six leave enough room for both tests without any initial distance bound. -/
public theorem lin_spare (c : T.card=64)
    (lim : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b)
    (mr : Disjoint M R) (budget : 2*k+66*b ≤ M.card) :
    ∃ S : Finset (Finset α), S ⊆ T ∧ S.card=6 ∧
      ∃ V ⊆ M, V.card=k ∧ ∀ D ∈ S, Disjoint V D := by
  obtain ⟨U,W,su,sw,uc,wc,sep⟩ :=
    lin_two (b:=6) (Z:=T) (by omega)
  have both : U ∪ W ⊆ T := union_subset su sw
  have f := lin_test_sum (U ∪ W)
    (R:=R) (b:=b) (fun D h E e ne => lim D (both h) E (both e) ne) M mr
  rw [card_union_of_disjoint sep,uc,wc,sum_union sep] at f
  have best : ∃ S : Finset (Finset α), S ⊆ T ∧ S.card=6 ∧
      (∑ D ∈ S, (M ∩ D).card) + k ≤ M.card := by
    by_cases h : (∑ D ∈ U, (M ∩ D).card)+k ≤ M.card
    · exact ⟨U,su,uc,h⟩
    exact ⟨W,sw,wc,by omega⟩
  obtain ⟨S,st,sc,x⟩ := best
  let G := S.biUnion fun D => M ∩ D
  have gs : G ⊆ M := by
    intro v h
    obtain ⟨D,_,e⟩ := mem_biUnion.mp h
    exact (mem_inter.mp e).1
  have gc : G.card ≤ ∑ D ∈ S, (M ∩ D).card := card_biUnion_le
  obtain ⟨V,v,vc⟩ := exists_subset_card_eq (show k ≤ (M \ G).card by
    rw [card_sdiff_of_subset gs];omega)
  refine ⟨S,st,sc,V,Subset.trans v sdiff_subset,vc,?_⟩
  intro D h
  apply disjoint_left.mpr
  intro y u g
  obtain ⟨w,no⟩ := mem_sdiff.mp (v u)
  exact no (mem_biUnion.mpr ⟨D,h,mem_inter.mpr ⟨w,g⟩⟩)

public theorem lin_six_pick (c : T.card=6)
    (lim : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → ((D ∩ E) \ R).card ≤ b)
    (inside : (R ∩ (A ∩ B)).card ≤ k)
    (budget : (A \ R).card + 15*b + 6*k ≤ 6*t) :
    ∃ D ∈ T, (D ∩ A ∩ B).card ≤ t := by
  let M := (A ∩ B) \ R
  have f := lin_test_sum T lim M sdiff_disjoint
  rw [c] at f
  have sub : M ⊆ A \ R := by
    intro x h
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  have := card_le_card sub
  by_contra ng
  have e : T.card*(t+1) ≤ ∑ D ∈ T, ((M ∩ D).card+k) := by
    rw [←sum_const_nat (f:=fun _ => t+1) (s:=T) (fun _ _ => rfl)]
    apply sum_le_sum
    intro D h
    have d : ¬ (D ∩ A ∩ B).card ≤ t := fun le => ng ⟨D,h,le⟩
    have rel : D ∩ A ∩ B ⊆ M ∩ D ∪ R ∩ (A ∩ B) := by
      intro x u
      simp only [M,mem_inter,mem_union,mem_sdiff] at u ⊢
      tauto
    have := (card_le_card rel).trans (card_union_le _ _)
    omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,c] at e
  omega

#print axioms lin_spare
#print axioms lin_six_pick

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

public theorem lin_answer
    (free : ∀ U : Finset α, U.card ≤ t → ∃ B ∈ F, Disjoint U B)
    (rc : R.card=2*t) (hit : ∀ H ∈ F, t ≤ (R ∩ H).card+h)
    (ha : A ∈ F) (cap : (R ∩ A).card ≤ t+k) :
    ∃ B ∈ F, (R \ (A ∪ B)).card ≤ 2*h ∧ (R ∩ (A ∩ B)).card ≤ k := by
  obtain ⟨Q,qr,qc,hi⟩ := lin_select
    (show R ∩ A ⊆ R from inter_subset_left) (show t ≤ R.card by omega)
  have ja : Q ∩ (R ∩ A) = Q ∩ A := by rw [←inter_assoc,inter_eq_left.mpr qr]
  rw [ja] at hi
  obtain ⟨B,hb,miss⟩ := free Q qc.le
  have := hit A ha
  have := hit B hb
  have := card_sdiff_add_card_inter Q A
  have eq := sdiff_union_of_subset qr
  have c : (R \ Q).card=t := by rw [card_sdiff_of_subset qr];omega
  have m := lin_half c miss (by rw [eq];exact hit B hb : t ≤ (((R \ Q) ∪ Q) ∩ B).card+h)
  have n := lin_cover (R \ Q) Q B A
  rw [eq,union_comm B A] at n
  have u := card_avoids (inter_subset_inter qr (Subset.rfl : A ⊆ A))
    (Disjoint.mono_left (show Q ∩ A ⊆ Q from inter_subset_left) miss)
  rw [inter_assoc R A B] at u
  exact ⟨B,hb,by omega,by omega⟩

public theorem lin_force_outside (K R A D V : Finset α)
    (avoids : Disjoint (R ∩ K) A) (vk : V ⊆ K) (va : Disjoint V A) (vd : Disjoint V D) :
    (K ∩ A).card+(K ∩ D).card+V.card ≤ K.card+((D ∩ A) \ R).card := by
  have sub : K ∩ A ∪ K ∩ D ⊆ K :=
    union_subset inter_subset_left inter_subset_left
  have dj : Disjoint (K ∩ A ∪ K ∩ D) V := disjoint_union_left.mpr
    ⟨Disjoint.mono_left inter_subset_right va.symm, Disjoint.mono_left inter_subset_right vd.symm⟩
  have all := card_le_card (union_subset sub vk)
  rw [card_union_of_disjoint dj] at all
  have e : K ∩ A ∩ (K ∩ D) ⊆ (D ∩ A) \ R := by
    intro x h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨k,a⟩ := mem_inter.mp u
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp v).2,a⟩,
      fun r => disjoint_left.mp avoids (mem_inter.mpr ⟨r,k⟩) a⟩
  have := card_le_card e
  have := card_union_add_card_inter (K ∩ A) (K ∩ D)
  omega

public theorem lin_shared_cut (rc : R.card=2*t)
    (small : (R ∩ K).card + k ≤ t)
    (free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A)
    (vc : V.card=k) :
    ∃ A ∈ F, Disjoint (R ∩ K) A ∧ Disjoint V A ∧ (R ∩ A).card ≤ t+k := by
  obtain ⟨P,u,pr,pc⟩ := exists_subsuperset_card_eq
    (show R ∩ K ⊆ R from inter_subset_left) (show (R ∩ K).card ≤ t-k by omega)
    (by omega)
  have lim : (P ∪ V).card ≤ t := by have := card_union_le P V;omega
  obtain ⟨A,ha,out⟩ := free _ lim
  obtain ⟨pa,va⟩ := disjoint_union_left.mp out
  have := card_avoids pr pa
  exact ⟨A,ha,Disjoint.mono_left u pa,va,by omega⟩

#print axioms lin_answer
#print axioms lin_force_outside
#print axioms lin_shared_cut

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {T T' T₁ T₂ T₃ : Finset (Finset α)}
open Nano.DelayedCounts (freq freq_le freq_sum count_points)

/- Only the first set R needs representatives. On the other side it
   suffices that K meets every edge with the stated lower bound. -/
public theorem lin_adaptive
    (free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A)
    (size : ∀ A ∈ F, A.card ≤ 5*t+z)
    (trace : ∀ D ∈ F, ∀ A ∈ F, ∀ B ∈ F, (D ∩ A ∩ B).card ≤ t →
        (D ∩ (A ∪ B)).card ≤ 2*t+z)
    (rr : LRow t F a b h R) (kc : K.card=2*t) (hit : ∀ H ∈ F, t ≤ (K ∩ H).card+e)
    (small : 2*(z+a+2*h+2*e+1)+66*b ≤ t)
    (fit : z+h+15*b+6*(z+a+2*h+2*e+1) ≤ 2*t) :
    t ≤ (R ∩ K).card+(z+a+2*h+2*e) := by
  by_contra ng
  let k := z+a+2*h+2*e+1
  have sm : (R ∩ K).card+k ≤ t := by unfold k;omega
  have budget : 2*k+66*b ≤ (K \ R).card := by
    have m := card_sdiff_add_card_inter K R
    rw [inter_comm] at m
    unfold k at *
    omega
  obtain ⟨T,ts,c,m,lim⟩ := rr.pool
  obtain ⟨S,st,sc,V,sub,vc,out⟩ :=
    lin_spare c lim (show Disjoint (K \ R) R from sdiff_disjoint) budget
  obtain ⟨A,ha,avoid,va,cap⟩ := lin_shared_cut rr.sz sm free vc
  obtain ⟨B,hb,cov,inside⟩ := lin_answer free rr.sz rr.hit ha cap
  have rem : (A \ R).card + 15*b + 6*k ≤ 6*t := by
    have j := card_sdiff_add_card_inter A R
    rw [inter_comm] at j
    have := rr.hit A ha
    have := size A ha
    unfold k
    omega
  obtain ⟨D,u,cut⟩ := lin_six_pick sc
    (fun I i J j ne => lim I (st i) J (st j) ne) inside rem
  have hd := ts (st u)
  have f := lin_force_outside K R A D V avoid (Subset.trans sub sdiff_subset) va (out D u)
  have leak : ((D ∩ A) \ R).card ≤ z+a+2*h := by
    have sub : (D ∩ A) \ R ⊆ (D ∩ (A ∪ B)) \ R := by
      intro x g;simp only [mem_sdiff,mem_inter,mem_union] at g ⊢;tauto
    have := card_le_card sub
    have := lin_leak R D (A ∪ B)
    have := trace D hd A ha B hb cut
    have := m D (st u)
    have := rr.sz
    omega
  have := hit A ha
  have := hit D hd
  unfold k at vc
  omega

public theorem lin_adaptive_uniform
    (free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A)
    (size : ∀ A ∈ F, A.card ≤ 5*t+z)
    (trace : ∀ D ∈ F, ∀ A ∈ F, ∀ B ∈ F, (D ∩ A ∩ B).card ≤ t →
        (D ∩ (A ∪ B)).card ≤ 2*t+z)
    (rr : LRow t F a b h R) (kk : LRow t F a b h K)
    (budget : 4*(z+a+4*h+1)+66*b ≤ t) :
    t ≤ (R ∩ K).card+(z+a+4*h) := by
  have e := lin_adaptive free size trace rr kk.sz kk.hit (by omega) (by omega)
  omega

#print axioms lin_adaptive
#print axioms lin_adaptive_uniform

end Nano.Delayed

/-! ## 6c. Applying the exchange lemma to the actual family -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lin_cut_pair (xc : X.card=t) (yc : Y.card=t) (xy : Disjoint X Y)
    (ix : I ⊆ X) (jy : J ⊆ Y) (eq : I.card=J.card) :
    ((X \ I) ∪ J).card=t ∧ (I ∪ (Y \ J)).card=t ∧
    Disjoint ((X \ I) ∪ J) (I ∪ (Y \ J)) ∧ ((X \ I) ∪ J) ∪ (I ∪ (Y \ J)) = X ∪ Y := by
  have xj : Disjoint (X \ I) J := Disjoint.mono sdiff_subset jy xy
  have iy : Disjoint I (Y \ J) := Disjoint.mono ix sdiff_subset xy
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint xj,card_sdiff_of_subset ix,←eq,Nat.sub_add_cancel (card_le_card ix),xc]
  · rw [card_union_of_disjoint iy,card_sdiff_of_subset jy,eq,Nat.add_sub_of_le (card_le_card jy),yc]
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨sdiff_disjoint,Disjoint.mono sdiff_subset sdiff_subset xy⟩,
      (Disjoint.mono ix jy xy).symm,sdiff_disjoint.symm⟩
  · ext x
    have xi : x ∈ I → x ∈ X := fun h => ix h
    have yj : x ∈ J → x ∈ Y := fun h => jy h
    simp only [mem_sdiff,mem_union]
    tauto

public theorem LBase.repartition (p : LBase t r z F)
    (root : LRoot t z F (X ∪ Y) Z) (xc : X.card=t) (yc : Y.card=t) (xy : Disjoint X Y)
    (ix : I ⊆ X) (jy : J ⊆ Y) (eq : I.card=J.card) :
    ∃ L, LCut t (LMain t z F) X Y I J L ∧
      ∃ A ∈ F, ((I ∪ (Y \ J)) ∩ A).card ≤ 141*z ∧ L ⊆ A ∧ (((X \ I) ∪ J) \ A).card ≤ 188*z := by
  obtain ⟨pc,qc,pq,u⟩ := lin_cut_pair xc yc xy ix jy eq
  rw [←u] at root
  obtain ⟨L,sz,cl,f,s,e⟩ := lc_complete p root pc qc pq
  rw [u] at cl
  exact ⟨L,⟨ix,jy,eq,sz,cl,f,s⟩,e⟩

public theorem LBase.full (p : LBase t r z F) (root : LRoot t z F (X ∪ Y) Z)
    (xc : X.card=t) (yc : Y.card=t) (xy : Disjoint X Y) :
    LFull t (LMain t z F) X Y := by
  refine ⟨root.widen,?_⟩
  intro I J ix jy eq
  obtain ⟨L,c,_⟩ := p.repartition root xc yc xy ix jy eq
  exact ⟨L,c⟩

#print axioms lin_cut_pair
#print axioms LBase.repartition
#print axioms LBase.full

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem LTriangle.swap (g : LTriangle t z F X Y Z) : LTriangle t z F Y X Z :=
  ⟨g.yc,g.xc,g.zc,g.xy.symm,g.yz,g.xz,by rw [union_comm];exact g.ab,g.bc,g.ac⟩

public theorem LTriangle.turn (g : LTriangle t z F X Y Z) : LTriangle t z F X Z Y :=
  ⟨g.xc,g.zc,g.yc,g.xz,g.xy,g.yz.symm,g.ac,g.ab,by rw [union_comm];exact g.bc⟩

public theorem LBase.close_rows (p : LBase t r z F)
    (rr : LMain t z F R) (kk : LMain t z F K) :
    t ≤ (R ∩ K).card+3009*z := by
  have large := p.room
  have pos := p.positive
  have e := lin_adaptive_uniform (z:=z) p.free
    (fun A h => (p.size A h).le.trans (by have := p.shift;omega))
    (fun _ x _ y _ w => p.trace x y w) rr kk (by omega)
  omega

public theorem LBase.frame (p : LBase t r z F) (g : LTriangle t z F X Y Z) :
    LFrame t (3009*z) (LMain t z F) X Y Z :=
  ⟨g.xc,g.yc,g.zc,g.xy,g.yz,g.xz,p.full g.ab g.xc g.yc g.xy,
    p.full g.bc g.yc g.zc g.yz,p.full g.ac g.xc g.zc g.xz,
    fun rr kk => p.close_rows rr kk⟩

public theorem lin_touch (A B H : Finset α) :
    (A ∩ H).card ≤ (B ∩ H).card+(A \ B).card := by
  have e : A ∩ H ⊆ B ∩ H ∪ (A \ B) := by
    intro x h; simp only [mem_sdiff,mem_inter,mem_union] at h ⊢;tauto
  exact (card_le_card e).trans (card_union_le _ _)

#print axioms LTriangle.swap
#print axioms LTriangle.turn
#print axioms LBase.close_rows
#print axioms LBase.frame
#print axioms lin_touch

end Nano.Delayed

/-! ## 7. Four edges and the incidence contradiction -/

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public structure LWindow (t z a : ℕ) : Prop where
  big : 18054*z ≤ a
  half : 2*a ≤ t
  fit : 24*a+t ≤ 8*t
  gain : 20109*z < a

omit [DecidableEq α] in
public theorem LBase.window (p : LBase t r z F) : LWindow t z (29*t/100) := by
  have := p.room
  have := p.positive
  constructor <;> omega

public theorem lin_cap (ix : I ⊆ X) (ia : I.card=a) (ih : Disjoint I H) :
    (X ∩ H).card + a ≤ X.card := by
  have s : X ∩ H ⊆ X \ I := by
    intro x g;obtain ⟨u,v⟩ := mem_inter.mp g
    exact mem_sdiff.mpr ⟨u,disjoint_left.mp ih.symm v⟩
  have e := card_le_card s
  rw [card_sdiff_of_subset ix] at e
  have := card_le_card ix
  omega

#print axioms LBase.window
#print axioms lin_cap

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/- A single test, adapted to the edge H, bounds the mass of H on
   the union of the three blocks. Only two upper bounds are needed. -/
public theorem lc_mass_ordered (tx : X.card=t) (ty : Y.card=t)
    (lo : t ≤ (X ∩ H).card + (Y ∩ H).card + h)
    (le : (X ∩ H).card ≤ (Y ∩ H).card)
    (cap : (Y ∩ H).card + a ≤ t) (fit : 2*a ≤ t)
    (test : ∀ {I J : Finset α}, I ⊆ X → J ⊆ Y → I.card = J.card →
      a ≤ I.card → 2*I.card ≤ t → t ≤ (((X \ I) ∪ J ∪ Z) ∩ H).card + k) :
    2*t ≤ (X ∩ H).card + (Y ∩ H).card + (Z ∩ H).card + (h+k) := by
  let b := min (t/2) (t-(Y ∩ H).card)
  have byc : b ≤ (Y \ H).card := by
    have := card_sdiff_add_card_inter Y H
    unfold b
    omega
  obtain ⟨J,j,jc⟩ := exists_subset_card_eq byc
  have dj : Disjoint J H := Disjoint.mono_left j sdiff_disjoint
  obtain ⟨I,ix,ic,hit⟩ := lin_select
    (show X ∩ H ⊆ X from inter_subset_left) (show b ≤ X.card by unfold b;omega)
  rw [←inter_assoc,inter_eq_left.mpr ix] at hit
  have e := test ix (Subset.trans j sdiff_subset) (ic.trans jc.symm)
    (by unfold b at *;omega) (by unfold b at *;omega)
  rw [union_inter_distrib_right,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp dj,union_empty] at e
  have := card_union_le ((X \ I) ∩ H) (Z ∩ H)
  have := lin_trim X I H ix
  unfold b at *
  omega

public theorem lc_mass (tx : X.card=t) (ty : Y.card=t)
    (lo : t ≤ ((X ∪ Y) ∩ H).card + h)
    (capx : (X ∩ H).card + a ≤ t) (capy : (Y ∩ H).card + a ≤ t)
    (fit : 2*a ≤ t)
    (test : ∀ {I J : Finset α}, I ⊆ X → J ⊆ Y → I.card = J.card →
      a ≤ I.card → 2*I.card ≤ t → t ≤ (((X \ I) ∪ J ∪ Z) ∩ H).card + k)
    (back : ∀ {J I : Finset α}, J ⊆ Y → I ⊆ X → J.card = I.card →
      a ≤ J.card → 2*J.card ≤ t → t ≤ (((Y \ J) ∪ I ∪ Z) ∩ H).card + k) :
    2*t ≤ (X ∩ H).card + (Y ∩ H).card + (Z ∩ H).card + (h+k) := by
  rw [union_inter_distrib_right] at lo
  have := card_union_le (X ∩ H) (Y ∩ H)
  rcases Nat.le_total (X ∩ H).card (Y ∩ H).card with q|q
  · exact lc_mass_ordered tx ty (by omega) q capy fit test
  rw [Nat.add_comm (X ∩ H).card (Y ∩ H).card]
  exact lc_mass_ordered ty tx (by omega) q capx fit back

public theorem lc_sum_trim (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (ix : I ⊆ X) (ih : Disjoint I H) :
    ((((X \ I) ∪ Y ∪ Z) ∩ H).card) =
      (X ∩ H).card + (Y ∩ H).card + (Z ∩ H).card := by
  have eq := lin_trim X I H ix
  rw [disjoint_iff_inter_eq_empty.mp ih,card_empty,Nat.add_zero] at eq
  have one : Disjoint ((X \ I) ∩ H) (Y ∩ H) :=
    Disjoint.mono (Subset.trans inter_subset_left sdiff_subset) inter_subset_left xy
  have two : Disjoint (((X \ I) ∪ Y) ∩ H) (Z ∩ H) :=
    Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_union_left.mpr ⟨Disjoint.mono_left sdiff_subset xz,yz⟩)
  rw [union_inter_distrib_right,card_union_of_disjoint two,
      union_inter_distrib_right,card_union_of_disjoint one,eq]

#print axioms lc_mass_ordered
#print axioms lc_mass
#print axioms lc_sum_trim

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lc_probe (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (hh : H ∈ F) (ix : I ⊆ X) (jy : J ⊆ Y) (eq : I.card=J.card)
    (sm : 2*I.card ≤ t) (level : (18054*z ≤ I.card ∧ 6018*z ≤ m) ∨ 9027*z ≤ m) :
    t ≤ (((X \ I) ∪ J ∪ Z) ∩ H).card + (630*z+m) := by
  have f := p.frame g
  obtain ⟨L,c⟩ := f.ab.cut ix jy eq
  have budget : 26*(3009*z)+4 ≤ t := by have := p.room;have := p.positive;omega
  have lim : (Z \ L).card ≤ m := by
    rcases level with ⟨u,v⟩|u
    · have := lc_late_scale f c budget (by omega) sm
      omega
    have := lc_late_medium f c budget sm
    omega
  let P := (X \ I) ∪ J
  have hit := c.first.hit H hh
  change t ≤ ((P ∪ L) ∩ H).card + 630*z at hit
  have e : (P ∪ L) \ (P ∪ Z) ⊆ L \ Z := by
    intro x h;simp only [mem_sdiff,mem_union] at h ⊢;tauto
  have := card_le_card e
  have := lin_touch (P ∪ L) (P ∪ Z) H
  have j := card_sdiff_add_card_inter L Z
  rw [inter_comm,c.unit] at j
  have e := card_sdiff_add_card_inter Z L
  rw [g.zc] at e
  change t ≤ ((P ∪ Z) ∩ H).card + (630*z+m)
  omega

public theorem lc_three (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (hh : H ∈ F) (capx : (X ∩ H).card + a ≤ t) (capy : (Y ∩ H).card + a ≤ t)
    (sm : 2*a ≤ t) (level : (18054*z ≤ a ∧ 6018*z ≤ m) ∨ 9027*z ≤ m) :
    2*t ≤ (X ∩ H).card + (Y ∩ H).card + (Z ∩ H).card + (47*z+(630*z+m)) := by
  refine lc_mass g.xc g.yc (g.ab.row.hit H hh) capx capy sm ?_ ?_
  · intro I J ix jy eq big s
    exact lc_probe p g hh ix jy eq s (by omega)
  intro J I jy ix eq big s
  exact lc_probe p g.swap hh jy ix eq s (by omega)

/- No assumption on how these hits are distributed among the blocks. -/
public theorem lc_universal (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (hh : H ∈ F) :
    2*t ≤ ((X ∪ Y ∪ Z) ∩ H).card + 9704*z := by
  have h := lc_three (a:=0) (m:=9027*z) p g hh
    (by rw [Nat.add_zero,←g.xc];exact card_le_card inter_subset_left)
    (by rw [Nat.add_zero,←g.yc];exact card_le_card inter_subset_left)
    (by omega) (.inr le_rfl)
  have e := lc_sum_trim g.xy g.xz g.yz (empty_subset X) (disjoint_empty_left H)
  rw [sdiff_empty] at e
  omega

public theorem lc_filtered (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (big : 18054*z ≤ a) (sm : 2*a ≤ t) (ix : I ⊆ X) (jy : J ⊆ Y)
    (ia : I.card=a) (ja : a ≤ J.card) (hh : H ∈ F)
    (ih : Disjoint I H) (jh : Disjoint J H) :
    2*t ≤ (((X \ I) ∪ Y ∪ Z) ∩ H).card + 6695*z := by
  have := lin_cap ix ia ih
  have := lin_cap jy rfl jh
  have := g.xc
  have := g.yc
  have := lc_three (a:=a) (m:=6018*z) p g hh (by omega) (by omega) sm (.inl ⟨big,le_rfl⟩)
  rw [lc_sum_trim g.xy g.xz g.yz ix ih]
  omega

#print axioms lc_probe
#print axioms lc_three
#print axioms lc_universal
#print axioms lc_filtered

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lin_keep (sub : R ⊆ U) (sz : R.card=2*t) (cost : (R \ A).card ≤ b) :
    2*t ≤ (U ∩ A).card + b := by
  have := card_sdiff_add_card_inter R A
  have := card_le_card (inter_subset_inter sub (Subset.rfl : A ⊆ A))
  omega

/- Each supporting edge can now be an arbitrary response to the
   corresponding exclusion. It need not contain the completing block. -/
public theorem lc_side (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (w : LWindow t z a) (ix : I ⊆ X) (jy : J ⊆ Y)
    (ia : I.card=a) (ja : J.card=a) :
    ∃ A ∈ F, Disjoint (Y \ J) A ∧
      2*t ≤ (((X \ I) ∪ Y ∪ Z) ∩ A).card + 6695*z := by
  have c : (Y \ J).card = t-a := by rw [card_sdiff_of_subset jy,g.yc,ja]
  have fit : (I ∪ (Y \ J)).card ≤ t := by
    have := card_union_le I (Y \ J)
    have := w.half
    omega
  obtain ⟨A,ha,out⟩ := p.free _ fit
  obtain ⟨ih,jh⟩ := disjoint_union_left.mp out
  exact ⟨A,ha,jh,lc_filtered p g w.big w.half ix (show Y \ J ⊆ Y from sdiff_subset)
    ia (by have := w.half;omega) ha ih jh⟩

public theorem lc_fourth (p : LBase t r z F)
    (w : LWindow t z a) (ia : I.card=a) (ja : J.card=a) (ka : K.card=a)
    (out : Disjoint (Y \ J) A) (ext : Disjoint (Z \ K) B)
    (small : 8*((A \ (Y ∪ Z)) ∩ D).card ≤ t) :
    ∃ H ∈ F, Disjoint I H ∧ Disjoint J H ∧ Disjoint (D ∩ A ∩ B) H := by
  let V := (A \ (Y ∪ Z)) ∩ D
  have s : (I ∪ J ∪ K ∪ V).card ≤ t := by
    have := card_union_le I J
    have := card_union_le (I ∪ J) K
    have := card_union_le (I ∪ J ∪ K) V
    have := w.fit
    change 8*V.card ≤ t at small
    omega
  obtain ⟨H,hh,avoid⟩ := p.free _ s
  have sub : D ∩ A ∩ B ⊆ I ∪ J ∪ K ∪ V := by
    intro x h
    obtain ⟨g,b⟩ := mem_inter.mp h
    obtain ⟨d,a⟩ := mem_inter.mp g
    by_cases j : x ∈ J
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ j))
    by_cases k : x ∈ K
    · exact mem_union_left _ (mem_union_right _ k)
    have ny : x ∉ Y := fun y => disjoint_left.mp out (mem_sdiff.mpr ⟨y,j⟩) a
    have nz : x ∉ Z := fun z => disjoint_left.mp ext (mem_sdiff.mpr ⟨z,k⟩) b
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,fun e =>
      (mem_union.mp e).elim ny nz⟩,d⟩)
  have no := Disjoint.mono_left sub avoid
  simp only [disjoint_union_left] at avoid
  exact ⟨H,hh,avoid.1.1.1,avoid.1.1.2,no⟩
#print axioms lin_keep
#print axioms lc_side
#print axioms lc_fourth

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem LBase.incidence_limit (p : LBase t r z F)
    (hd : D ∈ F) (ha : A ∈ F) (hb : B ∈ F) (hh : H ∈ F)
    (out : Disjoint (D ∩ A ∩ B) H) (U : Finset α) :
    (U ∩ D).card + (U ∩ A).card + (U ∩ B).card + (U ∩ H).card ≤ U.card + 5*t+z := by
  have sub : D ∪ A ∪ B ∪ H ⊆ U ∪ (D \ U) ∪ (A \ U) ∪ (B \ U) ∪ (H \ U) := by
    intro x h
    by_cases u : x ∈ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ u)))
    simp only [mem_sdiff,mem_union,u,not_false_eq_true,and_true,false_or] at h ⊢
    exact h
  have lim := (p.budget hd ha hb hh out).trans (card_le_card sub)
  have := card_union_le U (D \ U)
  have := card_union_le (U ∪ (D \ U)) (A \ U)
  have := card_union_le (U ∪ (D \ U) ∪ (A \ U)) (B \ U)
  have := card_union_le (U ∪ (D \ U) ∪ (A \ U) ∪ (B \ U)) (H \ U)
  have e : ∀ G ∈ F, (G \ U).card + (U ∩ G).card=r := by
    intro G h
    rw [inter_comm,card_sdiff_add_card_inter,p.size G h]
  have := e D hd
  have := e A ha
  have := e B hb
  have := e H hh
  have := p.shift
  have := p.large
  omega

public theorem LBase.excess (p : LBase t r z F) (w : LWindow t z a)
    (hd : D ∈ F) (ha : A ∈ F) (hb : B ∈ F) (hh : H ∈ F)
    (out : Disjoint (D ∩ A ∩ B) H) (sz : U.card+a ≤ 3*t)
    (dw : 2*t ≤ (U ∩ D).card + 23*z)
    (aw : 2*t ≤ (U ∩ A).card + 6695*z)
    (bw : 2*t ≤ (U ∩ B).card + 6695*z)
    (hw : 2*t ≤ (U ∩ H).card + 6695*z) : False := by
  have := p.incidence_limit hd ha hb hh out U
  have := w.gain
  omega

public theorem LBase.four_edges (p : LBase t r z F) (g : LTriangle t z F X Y Z)
    (w : LWindow t z a) (ix : I ⊆ X) (jy : J ⊆ Y) (kz : K ⊆ Z)
    (ia : I.card=a) (ja : J.card=a) (ka : K.card=a) : False := by
  obtain ⟨A,ha,out,aw⟩ := lc_side p g w ix jy ia ja
  obtain ⟨B,hb,ext,bw⟩ := lc_side p g.turn w ix kz ia ka
  rw [union_assoc,union_comm Z Y,←union_assoc] at bw
  have s : (A \ (Y ∪ Z)).card ≤ 6*t := (card_le_card sdiff_subset).trans (p.short_edge ha)
  obtain ⟨D,hd,near,small,_⟩ := g.bc.pick _ s sdiff_disjoint
  obtain ⟨H,hh,ih,jh,none⟩ := lc_fourth p w ia ja ka out ext small
  have sub : Y ∪ Z ⊆ (X \ I) ∪ Y ∪ Z := by
    rw [union_assoc];exact subset_union_right
  have dw := lin_keep sub g.bc.row.sz near
  have hw := lc_filtered p g w.big w.half ix jy ia ja.ge hh ih jh
  have sz : ((X \ I) ∪ Y ∪ Z).card + a ≤ 3*t := by
    have := card_union_le ((X \ I) ∪ Y) Z
    have e := card_union_le (X \ I) Y
    rw [card_sdiff_of_subset ix,g.xc,ia,g.yc] at e
    have := g.zc
    have := w.half
    omega
  exact p.excess w hd ha hb hh none sz dw aw bw hw

#print axioms LBase.incidence_limit
#print axioms LBase.excess
#print axioms LBase.four_edges

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem LBase.endgame (p : LBase t r z F) : False := by
  obtain ⟨X,Y,Z,g⟩ := p.triangle
  have w := p.window
  have fit : 29*t/100 ≤ t := by omega
  obtain ⟨I,ix,ia⟩ := exists_subset_card_eq (fit.trans_eq g.xc.symm)
  obtain ⟨J,jy,ja⟩ := exists_subset_card_eq (fit.trans_eq g.yc.symm)
  obtain ⟨K,kz,ka⟩ := exists_subset_card_eq (fit.trans_eq g.zc.symm)
  exact p.four_edges g w ix jy kz ia ja ka

public theorem linear_finite (ht : 1 ≤ t) (hr : 3 ≤ r)
    (size : ∀ A ∈ F, A.card=r) (rule : LRule r F)
    (free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A) :
    400001*t < 80000*(r+2) := by
  by_contra ng
  have start : LStart t r F := ⟨ht,hr,by omega,size,rule,free⟩
  obtain ⟨z,p⟩ := start.normalize (by omega)
  exact p.endgame

#print axioms LBase.endgame
#print axioms linear_finite

end Nano.Delayed

/-! ## 8. Arbitrary families and integer rounding -/

namespace Nano.Delayed
open Finset

public def Covers {α : Type} [DecidableEq α] (H : Set (Finset α)) (n : ℕ) : Prop :=
  ∃ T : Finset α, T.card ≤ n ∧ ∀ A ∈ H, (A ∩ T).Nonempty

variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {H : Set (Finset α)} {n : ℕ}

public theorem avoid_of_failure (bad : ¬ Covers H n) (U : Finset α) (h : U.card ≤ n) :
    ∃ A ∈ H, Disjoint U A := by
  by_contra fail
  apply bad
  refine ⟨U,h,?_⟩
  intro A ha
  have e : ¬ Disjoint U A := fun d => fail ⟨A,ha,d⟩
  obtain ⟨z,zu,za⟩ := not_disjoint_iff.mp e
  exact ⟨z,mem_inter.mpr ⟨za,zu⟩⟩

public theorem finite_failure (bad : ¬ Covers H n) :
    ∃ F : Finset (Finset α), (↑F : Set (Finset α)) ⊆ H ∧ ¬ Covers (↑F : Set (Finset α)) n := by
  classical
  induction n generalizing H with
  | zero =>
    obtain ⟨A,ha,_⟩ := avoid_of_failure bad ∅ (by simp)
    refine ⟨{A},?_,?_⟩
    · simpa using ha
    rintro ⟨T,ht,t⟩
    obtain ⟨z,hz⟩ := t A (by simp)
    have := card_pos.mpr ⟨z,(mem_inter.mp hz).2⟩
    omega
  | succ n ih =>
    obtain ⟨A,ha,_⟩ := avoid_of_failure bad ∅ (by simp)
    let L := fun x => {B | B ∈ H ∧ x ∉ (B : Finset α)}
    have fail : ∀ x, ¬ Covers (L x) n := by
      intro x
      rintro ⟨T,ht,hT⟩
      apply bad
      refine ⟨insert x T,le_trans (card_insert_le _ _) (by omega),?_⟩
      intro B hb
      by_cases xb : x ∈ B
      · exact ⟨x,mem_inter.mpr ⟨xb,mem_insert_self _ _⟩⟩
      obtain ⟨z,hz⟩ := hT B ⟨hb,xb⟩
      exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_insert_of_mem (mem_inter.mp hz).2⟩⟩
    choose S sub miss using fun x => ih (fail x)
    refine ⟨insert A (A.biUnion S),?_,?_⟩
    · intro B hb
      change B ∈ insert A (A.biUnion S) at hb
      rcases mem_insert.mp hb with rfl | hb
      · exact ha
      obtain ⟨x,_,hB⟩ := mem_biUnion.mp hb
      exact (sub x hB).1
    rintro ⟨T,ht,hT⟩
    obtain ⟨x,hx⟩ := hT A (mem_insert_self _ _)
    obtain ⟨xa,xt⟩ := mem_inter.mp hx
    apply miss x
    refine ⟨T.erase x,by rw [card_erase_of_mem xt]; omega,?_⟩
    intro B hb
    have xb := (sub x hb).2
    obtain ⟨y,hy⟩ := hT B (mem_insert_of_mem (mem_biUnion.mpr ⟨x,xa,hb⟩))
    obtain ⟨yb,yt⟩ := mem_inter.mp hy
    exact ⟨y,mem_inter.mpr ⟨yb,mem_erase.mpr ⟨fun e => xb (e ▸ yb),yt⟩⟩⟩

#print axioms avoid_of_failure
#print axioms finite_failure

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

variable {𝓗 : Set (Finset α)}

public theorem linear_obstruction (ht : 1 ≤ t) (hr : 3 ≤ r)
    (size : ∀ A ∈ 𝓗, A.card=r)
    (rule : ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ 𝓗, A ⊆ U →
      ∃ x ∈ A, ∀ B ∈ 𝓗, B ⊆ U → x ∈ B)
    (bad : ¬ Covers 𝓗 t) :
    400001*t < 80000*(r+2) := by
  obtain ⟨G,sub,fail⟩ := finite_failure bad
  refine linear_finite (F:=G) ht hr (fun A a => size A (sub a)) ?_ (avoid_of_failure fail)
  intro U lim A ha u
  obtain ⟨x,xa,all⟩ := rule U lim A (sub ha) u
  exact ⟨x,xa,fun B hb => all B (sub hb)⟩

public def linCeil (r : ℕ) := (80000*(r+2)+400000)/400001

public theorem lin_round (r k : ℕ) :
    linCeil r ≤ k ↔ 80000*(r+2) ≤ 400001*k := by
  unfold linCeil
  omega

public theorem linear_transversal (hr : 3 ≤ r)
    (size : ∀ A ∈ 𝓗, A.card=r)
    (rule : ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ 𝓗, A ⊆ U →
      ∃ x ∈ A, ∀ B ∈ 𝓗, B ⊆ U → x ∈ B) :
    ∃ T : Finset α, 400001*T.card < 80000*(r+2)+400001 ∧
      ∀ A ∈ 𝓗, ∃ x ∈ T, x ∈ A := by
  have pos : 1 ≤ linCeil r := by unfold linCeil;omega
  have cover : Covers 𝓗 (linCeil r) := by
    by_contra ng
    exact (Nat.not_lt.mpr ((lin_round r _).mp le_rfl)) (linear_obstruction pos hr size rule ng)
  obtain ⟨T,sz,h⟩ := cover
  refine ⟨T,by unfold linCeil at sz;omega,?_⟩
  intro A ha
  obtain ⟨x,xh⟩ := h A ha
  exact ⟨x,(mem_inter.mp xh).2,(mem_inter.mp xh).1⟩

public theorem linear_cover (hr : 3 ≤ r)
    (size : ∀ A ∈ 𝓗, A.card=r)
    (rule : ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ 𝓗, A ⊆ U →
      ∃ x ∈ A, ∀ B ∈ 𝓗, B ⊆ U → x ∈ B) :
    ∃ T : Finset α, T.card ≤ linCeil r ∧ ∀ A ∈ 𝓗, ∃ x ∈ T, x ∈ A := by
  obtain ⟨T,c,h⟩ := linear_transversal hr size rule
  exact ⟨T,by unfold linCeil;omega,h⟩

#print axioms linear_obstruction
#print axioms lin_round
#print axioms linear_transversal
#print axioms linear_cover

end Nano.Delayed

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

/- Integer comparison with the explicit coefficient of LINEAR-ERRORS.md
   (Davis et al., revision d48bc0af9). These are upper bounds only. -/
public def linPrior (r : ℕ) := (100000000*(r+2)+500000000)/500000001

public theorem lin_prior_round (r k : ℕ) :
    linPrior r ≤ k ↔ 100000000*(r+2) ≤ 500000001*k := by
  unfold linPrior
  omega

public theorem lin_no_larger (r : ℕ) : linCeil r ≤ linPrior r := by
  apply (lin_round r _).mpr
  have := (lin_prior_round r _).mp (le_refl (linPrior r))
  omega

public theorem lin_strict_sequence (k : ℕ) (pos : 1 ≤ k) :
    linCeil (400001*k-2)=80000*k ∧
    80000*k < linPrior (400001*k-2) := by
  unfold linPrior linCeil
  omega

public theorem lin_second_class (t : ℕ) :
    (linCeil (5*t+2) ≤ t ↔ 320000 ≤ t) ∧ (linPrior (5*t+2) ≤ t ↔ 400000000 ≤ t) := by
  rw [lin_round,lin_prior_round]
  omega

public theorem lin_example :
    linCeil 1600002=320000 ∧ linPrior 1600002=320001 := by decide

#print axioms lin_prior_round
#print axioms lin_no_larger
#print axioms lin_strict_sequence
#print axioms lin_second_class
#print axioms lin_example

end Nano.Delayed

/-! ## 9. Interface with the benchmark definitions -/

/-!
Comparison file for Erdős problem 616, Nanø Labs Research, 2026.

Modified extract from the Formal Conjectures project, Apache License 2.0.
https://github.com/google-deepmind/formal-conjectures/tree/5f895c05f41b1e370046994efbea9156eccb9252
From FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean:
retain the four definitions below, omit all other declarations, adapt imports to
Mathlib v4.37.1 and use them to state a quantitative upper bound for all ranks ≥ 3.
The four definitions are qualified explicitly under Nano.Delayed.FC to allow
comparison in the same project as other ranks.
-/

namespace Nano.Delayed.FC

namespace Set

@[expose] public def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Finset

variable {V : Type*} [DecidableEq V]

@[expose] public def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

@[expose] public def hypergraphInduce (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Hypergraph

@[expose] public noncomputable def localTransversalBound (r v a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Finset.IsUniform H r →
    (∀ S : Finset (Fin n), S.card ≤ v →
      Set.HasFiniteTransversal (Finset.hypergraphInduce H S : Set (Finset (Fin n))) a) →
    Set.HasFiniteTransversal (H : Set (Finset (Fin n))) b), (b : ℕ∞)

end Hypergraph

end Nano.Delayed.FC

namespace Nano.Delayed
open Finset

variable {α : Type} [DecidableEq α] {t η m n k b r z s h : ℕ}
    {X Y Z I J K L P Q R S H M N U V A B C D E G : Finset α}
    {W : Finset α → Prop} {F : Finset (Finset α)} {a a' a'' d e u v q w : ℕ}

public theorem lin_numbered (r : ℕ) (hr : 3 ≤ r) (n : ℕ)
    (H : Finset (Finset (Fin n))) (h : FC.Finset.IsUniform H r)
    (p : ∀ S : Finset (Fin n), S.card ≤ 3*r-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) :
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) (linCeil r) := by
  refine linear_cover (𝓗:= (↑H : Set (Finset (Fin n)))) hr h ?_
  intro S s A a sub
  obtain ⟨D,c,g⟩ := p S s
  obtain ⟨z,d,q⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
  refine ⟨z,q,?_⟩
  intro B b u
  obtain ⟨w,e,j⟩ := g B (mem_filter.mpr ⟨b,u⟩)
  have eq := card_le_one.mp c w e z d
  exact eq ▸ j

public theorem erdos_616_linear (r : ℕ) (hr : 3 ≤ r) :
    FC.Hypergraph.localTransversalBound r (3*r-3) 1 ≤
      (((80000*(r+2)+400000)/400001 : ℕ) : ℕ∞) :=
  iInf₂_le (linCeil r) (lin_numbered r hr)

public theorem erdos_616_second_class (t : ℕ) (ht : 320000 ≤ t) :
    FC.Hypergraph.localTransversalBound (5*t+2) (3*(5*t+2)-3) 1 ≤ (t : ℕ∞) := by
  have c := (lin_second_class t).1.mpr ht
  exact (erdos_616_linear (5*t+2) (by omega)).trans (by exact_mod_cast c)

#print axioms lin_numbered
#print axioms erdos_616_linear
#print axioms erdos_616_second_class

end Nano.Delayed
