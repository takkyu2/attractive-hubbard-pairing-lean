module

public import Pairing.SimultaneousActivity
public import Pairing.Collision
public import Pairing.BinSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Restricting the reference clocks to one region -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] (F : J → C) (c : C)

def sites := univ.filter (fun j => F j = c)

def selectMark : Mark J → Mark J
  | none => none
  | some p => if F p.1 = c then some p else none

omit [Fintype J] in
theorem select_spec {j : J} {p : Bool} (hj : F j = c) {q : Mark J} :
    selectMark F c q = some (j,p) ↔ q = some (j,p) := by
  cases q with
  | none => simp [selectMark]
  | some q =>
    rw [selectMark]
    split
    · exact Iff.rfl
    rename_i hi
    constructor
    · intro h; contradiction
    intro h
    cases h
    exact (hi hj).elim

omit [Fintype J] in
theorem preserves : Function.Injective (fun p => fun c => selectMark F c p) := by
  intro p q he
  cases p with
  | some p => exact ((select_spec F (F p.1) rfl).mp
      (show selectMark F (F p.1) q = some (p.1,p.2) by simpa [selectMark] using (congrFun he (F p.1)).symm)).symm
  | none =>
    cases q with
    | none => rfl
    | some q => simpa [selectMark] using congrFun he (F q.1)

def piece (w : Fock J) (x : ℝ) : Mark J → ℝ
  | none => 1
  | some p => if F p.1 = c ∧ w.1 p.1 = p.2 then x else 0

def unit (w : Fock J) (x : ℝ) (q : Mark J) :=
  piece F c w x q / (1+x*(sites F c).card)

variable (w : Fock J) {x : ℝ}

theorem unit_nn (hx : 0 ≤ x) (q : Mark J) : 0 ≤ unit F c w x q := by
  cases q <;> simp only [unit,piece] <;> positivity

theorem unit_sum (x : ℝ) (f : Option J → ℝ) :
    ∑ q, f (Option.map Prod.fst q) * unit F c w x q =
      (f none + ∑ j ∈ sites F c, f (some j)*x)/(1+x*(sites F c).card) := by
  simp only [unit,← mul_div_assoc,← Finset.sum_div]
  congr 1
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have he (j : J) : (∑ b, f (some j) * piece F c w x (some (j,b))) =
      if F j = c then f (some j)*x else 0 := by
    by_cases hj : F j = c <;> simp [piece,hj]
  simp only [sites,Option.map_some,Option.map_none,he,← sum_filter,show piece F c w x none = 1 by rfl,mul_one]

theorem unit_one (hx : 0 ≤ x) : ∑ q, unit F c w x q = 1 := by
  have he := unit_sum F c w x (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul] at he
  rw [he,mul_comm (_ : ℝ) x,div_self (by positivity)]

end AH.Census.Group
