module

public import Pairing.RowSupport
public import Pairing.Kraus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Isometries that preserve each parity and leave the exterior algebra fixed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Tensor Kraus Rotation

variable {X κ : Type} [Fintype X] [Fintype κ] [DecidableEq κ]
  {S : Finset X} {C : Columns (Fock X) κ} {A B : Op X}
local notation "L" => Tensor.left (Fock X) κ
local notation "R" => Tensor.right (Fock X) κ

def Passes (C : Columns (Fock X) κ) (A : Op X) := L A * C = C * A

structure Passive (S : Finset X) (C : Columns (Fock X) κ) : Prop where
  iso : Cᵀ*C = 1
  fixed : ∀ x ∉ S, ∀ s, Passes C (c s x) ∧ Passes C (c s x)ᵀ
  singles : ∀ x, Passes C (mismatch x)

theorem Passes.mul (h : Passes C A) (g : Passes C B) : Passes C (A * B) := by
  rw [Passes,map_mul,Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem Passes.add (h : Passes C A) (g : Passes C B) : Passes C (A + B) := by
  rw [Passes,map_add,Matrix.add_mul,h,g,Matrix.mul_add]

theorem Passes.rotate (h : Passes C A) (U : SqR κ) : Passes (R U * C) A := by
  rw [Passes,← Matrix.mul_assoc,(commute A U).eq,Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem Passes.comm (h : Passes C A) (k : κ) : Commute (part C k) A := by
  have e := congrArg (fun D => Kraus.part D k) h
  rw [part_left,part_mul] at e
  exact e.symm

theorem Passive.rotate (h : Passive S C) {U : SqR κ} (hu : Uᵀ * U = 1) :
    Passive S (R Uᵀ * C) :=
  ⟨rotate_unit h.iso hu,
    fun x hx s => ⟨(h.fixed x hx s).1.rotate _,(h.fixed x hx s).2.rotate _⟩,
    fun x => (h.singles x).rotate _⟩

theorem Passive.away (h : Passive S C) (k : κ) : Away S (part C k) :=
  fun x hx s => ⟨(h.fixed x hx s).1.comm k,(h.fixed x hx s).2.comm k⟩

theorem Passive.preserves (h : Passive S C) (k : κ) : Preserves (part C k) :=
  fun x => ((h.singles x).comm k).symm

theorem Passive.cap (h : Passive S C) (k : κ) : Bound (part C k) ((4:ℝ)^S.card) := by
  apply sparse_cap (h.away k)
  intro i j
  have hh := congrArg (fun T : Op X => T j j) h.iso
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq] at hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow,sq]
  exact (single_le_sum (f := fun p => C p j * C p j) (fun _ _ => mul_self_nonneg _)
    (mem_univ (i,k))).trans_eq hh

end AH.Effective
