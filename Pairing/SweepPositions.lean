module

public import Pairing.GridProbe
import Mathlib.Tactic.Linarith

/-! # Locating pin and hopping rows in the full spacetime grid -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Records

variable {N m : ℕ}

abbrev Depth (N m : ℕ) := N*(m+1)
abbrev Stamp (N m : ℕ) := Fin (Depth N m+1)

def unpack : Stamp N m → Option (Fin N × Fin (m+1)) :=
  Fin.cases none fun k => some (finProdFinEquiv.symm k)

@[simp] theorem unpack_clock (i : Fin N) (k : Fin (m+1)) :
    unpack (clock i k) = some (i,k) := by
  simp only [clock,unpack,Fin.cases_succ,Equiv.symm_apply_apply]

theorem stamp_cases (s : Stamp N m) :
    s = 0 ∨ ∃ i k, s = clock i (k : Fin (m+1)) := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) s
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact .inr ⟨i,k,rfl⟩

theorem stamp_inj {i j : Fin N} {k l : Fin (m+1)} :
    clock i k = clock j l ↔ i = j ∧ k = l := by
  simp [clock,Fin.succ_inj]

theorem stamp_lt {i j : Fin N} {k l : Fin (m+1)} :
    clock i k < clock j l ↔ i < j ∨ i = j ∧ k < l := by
  have ha {i j : Fin N} {k l : Fin (m+1)} (h : i < j) : clock i k < clock j l := by
    have hh := Nat.mul_le_mul_left (m+1) (show i.val+1 ≤ j.val from h)
    rw [Nat.mul_add,Nat.mul_one] at hh
    simp only [clock,Fin.lt_def,Fin.val_succ,finProdFinEquiv_apply_val]
    omega
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact iff_of_true (ha hi) (.inl hi)
  · simp only [lt_self_iff_false,true_and,false_or]
    simp only [clock,Fin.lt_def,Fin.val_succ,finProdFinEquiv_apply_val,
      Nat.add_lt_add_iff_right]
  exact iff_of_false (ha hi).not_gt (by omega)

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]

def pinSlot (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] (i : Fin N) :=
  clock i (start X I).castSucc

def gateSlot (i : Fin N) (l : Index X I) := clock i ((order X I).symm l).castSucc

theorem pins_strict (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] :
    StrictMono (pinSlot (N := N) X I) := fun _ _ h => stamp_lt.mpr (.inl h)

theorem slot_mem {u v i : Fin N} {k : Fin (width X I+1)} (hi : i ≠ u) :
    pinSlot X I u < clock i k ∧ clock i k < pinSlot X I v ↔ u < i ∧ i < v := by
  simp only [pinSlot,stamp_lt,Ne.symm hi,false_and,or_false]
  have he : ¬ k < (start X I).castSucc := by
    change ¬k.val < 0; omega
  simp [he]

omit [AddCommGroup X] in
theorem gate_inj {i j : Fin N} {k l : Index X I} :
    gateSlot i k = gateSlot j l ↔ i = j ∧ k = l := by
  simp [gateSlot,stamp_inj]

end AH.Sweep
