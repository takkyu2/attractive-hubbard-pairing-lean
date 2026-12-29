module

public import Pairing.Blank
public import Pairing.TimedRows
import Mathlib.Tactic.Linarith

/-! # Keep one identity row after every complete time step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Wick

variable {n m : ℕ} {X : Type} [Fintype X]

def clock (i : Fin n) (j : Fin m) : Fin (n*m+1) :=
  (finProdFinEquiv (i,j)).succ

def tick (m : ℕ) (i : Fin n) := clock i (Fin.last m)

theorem tick_strict (m : ℕ) : StrictMono (tick (n := n) m) := by
  intro i j h
  simp only [tick,clock,Fin.lt_def,Fin.val_succ,finProdFinEquiv_apply_val]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h
    (Nat.succ_pos m)) _) _

theorem between (i v : Fin n) (j : Fin m) : clock i j.castSucc ≠ tick m v := by
  intro h
  have he := (finProdFinEquiv.injective (Fin.succ_injective _ h))
  exact Fin.castSucc_ne_last j (congrArg Prod.snd he)

theorem regroup (P : Fin (n*(m+1)+1) → Single X) :
    ordered P = P 0 * ordered (fun i : Fin n =>
      ordered (fun j : Fin m => P (clock i j.castSucc)) * P (tick m i)) := by
  rw [ordered,List.ofFn_succ,List.prod_cons,List.ofFn_mul,List.prod_flatten,List.map_ofFn,ordered]
  congr 3
  funext i
  simp only [Function.comp_apply]
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  have e (j : Fin (m+1)) (h : i.val * (m+1) + j.val < n*(m+1)) :
      (⟨_,h⟩ : Fin (n*(m+1))).succ = clock i j := by
    rw [clock]
    congr 1
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  simp only [e,tick,ordered]

variable (z : X) (R : Fin n → Fin m → Row X)

def padded := prepend (waitAt z) (flatten (fun i => Fin.snoc (α := fun _ => Row X) (R i) (waitAt z)))

def plain {l : ℕ} (P : Fin l → Row X) :=
  gates (Row.x ∘ P) (Row.y ∘ P) (Row.a ∘ P) (Row.b ∘ P)

def sparse {l : ℕ} (P : Fin (l+1) → Row X) :=
  Wick.Clock.system (Row.x ∘ P) (Row.y ∘ P) (Row.a ∘ P) (Row.b ∘ P)

omit [Fintype X] in
theorem padded_first : padded z R 0 = waitAt z := by simp [padded,prepend]

omit [Fintype X] in
theorem padded_tick (i : Fin n) : padded z R (tick m i) = waitAt z := by
  simp [padded,tick,clock,prepend,flatten]

omit [Fintype X] in
theorem padded_row (i : Fin n) (j : Fin m) : padded z R (clock i j.castSucc) = R i j := by
  simp [padded,clock,prepend,flatten]

theorem plain_apply {l : ℕ} (P : Fin l → Row X) (i : Fin l) :
    plain P i = (P i).action 0 := by simp [plain,Row.action,gates]

theorem regroup_plain :
    ordered (plain (padded z R)) = ordered (fun i => run (R i) 0) := by
  rw [regroup]
  simp only [plain_apply,padded_first,padded_tick,padded_row,wait_action,one_mul,mul_one,run]

theorem sparse_det :
    (sparse (padded z R)).det = (ordered (fun i => run (R i) 0)).trace := by
  rw [← regroup_plain z R]
  exact (Wick.Clock.trace_eq_det ..).symm

end AH.Sweep
