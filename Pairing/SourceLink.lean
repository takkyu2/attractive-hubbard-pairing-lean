module

public import Pairing.PrimaryChange
import Mathlib.Tactic.Ring

/-! # A source in a surplus-to-deficit slot and its exact coefficient -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {α : Type}

def addLink (B : SqR α) (u v : α) (a : ℝ) :=
  Matrix.of fun i j => B i j + if i = u ∧ j = v then a else 0

theorem addLink_only {B : SqR α} {u v i j : α} {a : ℝ}
    (hn : addLink B u v a i j ≠ B i j) : i = u ∧ j = v := by
  by_contra h
  exact hn (by simp [addLink,h])

theorem addLink_out (B C : SqR α) (u v : α) (a : ℝ) :
    B + addLink C u v a = addLink (B+C) u v a := by
  ext i j
  simp only [addLink,Matrix.add_apply,Matrix.of_apply,add_assoc]

theorem addLink_det [Fintype α] [DecidableEq α] (B : SqR α) (u v : α) (a : ℝ) :
    (addLink B u v a).det = B.det + a * B.adjugate v u := by
  have he : addLink B u v a = B.updateRow u (B u + a • Pi.single v 1) := by
    ext i j
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v <;> simp [addLink,hj]
    simp [addLink,hi]
  rw [he,det_updateRow_add,det_updateRow_smul,← Matrix.adjugate_apply,Matrix.updateRow_eq_self]

variable {X σ : Type} {n : ℕ} {A : σ → Placed n X} {L : SqR (Grid n X)}
  {u v : Grid n X}

theorem ArrayCore.inMove.link (he : ArrayCore.inMove A u v) (a : ℝ) :
    ArrayCore.PrimaryChange A L (addLink L u v a) := by
  intro i j hj
  obtain ⟨rfl,rfl⟩ := addLink_only hj
  exact he

theorem overlap_link {s d : Span n X} (i : s.Idx) (j : d.Idx) (a : ℝ) :
    overlap ((addLink L (s.pos i) (d.pos j) a).submatrix s.pos d.pos) =
      overlap (L.submatrix s.pos d.pos) + a := by
  simp only [overlap,Matrix.submatrix_apply,addLink,Matrix.of_apply,sum_add_distrib,
    s.pos_inj.eq_iff,d.pos_inj.eq_iff,ite_and]
  simp

end AH.Wick.Clock
