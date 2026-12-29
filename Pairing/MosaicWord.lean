module

public import Pairing.MosaicStep
public import Pairing.SizeWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two accepted half-bridges give the required short lift on a physical axis -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Census.Group Census.Group.Heat Census.Group.Heat.Motion
variable [NeZero L] (g : Spectral.Grid δ L) {x z y : X} {B C : Type}
  [Fintype B] [Fintype C] {d : B → ℕ} {u : B → ℝ}
  {d' : C → ℕ} {u' : C → ℝ} {A : Gauge} {a R σ H D : ℝ}
  {q : Word B I} {v : Word C I}

omit [Fintype X] [Fintype I] in
theorem from_words (h : solo A d u a R σ H D q) (h' : solo A d' u' a R σ H D v)
    (hy : x + dest δ q + dest δ v = y) (hL : 16*(D*σ) ≤ L) (o : X) (i : I) :
    From L (Cell.coord g o x i).val (Cell.coord g o y i).val (rise q i + rise v i) := by
  constructor
  · have he := (abs_add_le _ _).trans (add_le_add (h.2.1 i) (h'.2.1 i))
    unfold small
    exact_mod_cast (show (8:ℝ)*|(rise q i:ℝ)+rise v i| ≤ L by linarith only [he,hL])
  simp only [Int.cast_add,← project_rise g,Int.cast_natCast,ZMod.natCast_zmod_val,
    Cell.coord,← hy,map_sub,map_add,Pi.add_apply,Pi.sub_apply]
  abel

end AH.Mosaic
