module

public import Pairing.CycleTrace
public import Pairing.GridSignal
import Mathlib.Tactic.Abel

/-! # Rotating the cyclic contraction to place one specified tick at the seam -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
open GibbsTrace

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_shift (Q : Coord n → SqR ι) (b : Coord n) :
    (cycleProd Q).trace = (cycleProd (fun z => Q (z + b))).trace := by
  rw [cycle_trace,cycle_trace]
  let e := Equiv.addRight b
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ fun s => ?_
  symm
  refine Fintype.prod_equiv e _ _ fun z => ?_
  change Q (z+b) (s (z-1+b)) (s (z+b)) = Q (z+b) (s (z+b-1)) (s (z+b))
  rw [show z-1+b = z+b-1 by abel]

def rotateSlots (b : Coord n) : Equiv.Perm (Fin (side n)) :=
  ((zIndex n).trans (Equiv.addRight b)).trans (zIndex n).symm

theorem rotate_prod (P : Fin (side n) → SqR ι) (b : Coord n) :
    (List.ofFn P).prod.trace = (List.ofFn (fun i => P (rotateSlots b i))).prod.trace := by
  have h := trace_shift (P ∘ (zIndex n).symm) b
  simp only [cycleProd,Function.comp_def,Equiv.symm_apply_apply] at h
  exact h

abbrev finalSlot (n : ℕ) : Fin (side n) := Fin.last (n+3)

def toLast (v : Fin (side n)) := rotateSlots (zIndex n v - zIndex n (finalSlot n))

theorem toLast_value (v : Fin (side n)) : toLast v (finalSlot n) = v := by
  simp [toLast,rotateSlots]

theorem rotate_field (P : Fin (side n) → SqR ι) (v : Fin (side n)) (B : SqR ι) :
    (List.ofFn (fun i => P i * if i = v then B else 1)).prod.trace =
      ((List.ofFn (P ∘ toLast v)).prod * B).trace := by
  rw [rotate_prod _ (zIndex n v - zIndex n (finalSlot n))]
  have he (i) : toLast v i = v ↔ i = finalSlot n :=
    ((toLast v).injective.eq_iff' (toLast_value v))
  change (List.ofFn (fun i => P (toLast v i) * if toLast v i = v then B else 1)).prod.trace = _
  simp only [he]
  conv_lhs => rw [List.ofFn_succ',List.concat_eq_append,List.prod_append]
  conv_rhs => rw [List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp only [List.prod_singleton,finalSlot,Fin.castSucc_ne_last,ite_false,ite_true,
    mul_one,Function.comp_apply,mul_assoc]

end AH.Wire
