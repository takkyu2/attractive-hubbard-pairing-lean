module

public import Pairing.CensusPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A single electron hop seen through finitely many occupation bits -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open GibbsTrace Wire

variable {X I J : Type} [Fintype X] [Fintype J] (e : J ↪ X)

def bit (b : Bool) : ℝ := if b then 1 else 0

def totalAt (z : Fock J) (j : J) := bit (z.1 j) + bit (z.2 j)
def diffAt (z : Fock J) (j : J) := bit (z.1 j) - bit (z.2 j)

omit [Fintype J] in
theorem eq_of_local {z w : Fock J} (h : ∀ j, totalAt z j = totalAt w j)
    (k : ∀ j, diffAt z j = diffAt w j) : z = w := by
  have he (b c : Bool) (hc : bit b = bit c) : b = c := by
    cases b <;> cases c <;> simp_all only [bit,Bool.false_eq_true,ite_false,ite_true,
      zero_ne_one,one_ne_zero]
  unfold totalAt at h
  unfold diffAt at k
  apply Prod.ext <;> funext j <;> apply he <;> linarith only [h j,k j]

def agrees (z w : Fock J) (s : Bool) (x y : X) : Prop :=
  ∀ j, totalAt z j - totalAt w j = pin (e j) x - pin (e j) y ∧
       diffAt z j - diffAt w j = sign s * (pin (e j) x - pin (e j) y)

omit [Fintype J] [Fintype X] in
theorem matches_unique {z w v : Fock J} {s : Bool} {x y : X}
    (h : agrees e z w s x y) (k : agrees e z v s x y) : w = v :=
  eq_of_local (fun j => sub_right_injective ((h j).1.trans (k j).1.symm))
    (fun j => sub_right_injective ((h j).2.trans (k j).2.symm))

omit [Fintype J] [Fintype X] in
theorem must_change {z w : Fock J} {s : Bool} {x y : X} (h : agrees e z w s x y)
    (hn : z ≠ w) : ∃ j, pin (e j) x ≠ pin (e j) y := by
  by_contra! he
  apply hn
  apply eq_of_local <;> intro j
  · exact sub_eq_zero.mp (by simpa only [he,sub_self] using (h j).1)
  exact sub_eq_zero.mp (by simpa only [he,sub_self,mul_zero] using (h j).2)

omit [Fintype X] in
theorem defect {z w : Fock J} {s : Bool} {x y : X} (h : agrees e z w s x y)
    (hn : z ≠ w) (hz : odd z = ∅) (hw : odd w = ∅) : False := by
  obtain ⟨j,hj⟩ := must_change e h hn
  have he (a : Fock J) (ha : odd a = ∅) : diffAt a j = 0 := by
    have he : a.1 j = a.2 j := of_not_not fun h =>
      (notMem_empty j) (ha ▸ (mem_filter.mpr ⟨mem_univ j,h⟩ : j ∈ odd a))
    simp [diffAt,he]
  have hs := (h j).2
  rw [he _ hz,he _ hw,sub_self] at hs
  exact (mul_ne_zero (show sign s ≠ 0 by cases s <;> simp [sign])
    (sub_ne_zero.mpr hj)) hs.symm

theorem crossing {z w : Fock J} {s : Bool} {x y : X}
    (h : select e z * hop s x y * select e w ≠ 0) : agrees e z w s x y := by
  obtain ⟨a,b,hab⟩ : ∃ a b, (select e z * hop s x y * select e w) a b ≠ 0 := by
    by_contra! he
    exact h (Matrix.ext he)
  rw [select,select,Matrix.mul_diagonal,Matrix.diagonal_mul] at hab
  have hz : restrict e a = z := of_not_not fun h => hab (by simp [h])
  have hw : restrict e b = w := of_not_not fun h => hab (by simp [h])
  have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hab).1).2
  subst z; subst w
  intro j
  have he (u : Bits X) : charge (pin (e j)) u = bit (u (e j)) := by
    rw [charge,sum_eq_single_of_mem (e j) (mem_univ _)]
    · simp [pin,bit]
    intro k _ hk; simp [pin,hk]
  constructor
  · simpa only [potential,he,totalAt,restrict,Function.comp_apply] using
      (shift_hop (pin (e j)) s x y a b hp)
  simpa only [spin_at,diffAt,bit,restrict,Function.comp_apply] using! (spin_hop (e j) s x y a b hp)

end AH.Census
