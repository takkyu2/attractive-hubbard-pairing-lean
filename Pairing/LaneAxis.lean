module

public import Pairing.LaneProof
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing observed scores only for supported actual paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

variable {L : ℕ} {v₀ : E → ℤ} {D₀ : ℝ}

structure Lifts (S : Sheet u v p b η J) (L : ℕ) (v₀ : E → ℤ) where
  start : ∀ j, (S.L j).I → ℤ
  finish : ∀ j, (S.L j).Y → ℤ
  base : C → ℤ
  chart : ∀ j, Assigned.Chart u v (S.L j).d L (finish j) base v₀
  rise : ∀ j, (S.L j).Perm → (S.L j).Paths → (S.L j).I → ℤ
  short : ∀ j r f, S.cost j r f ≠ 0 → ∀ i, Assigned.From L (start j i)
    (finish j (r i)) (rise j r f i)

namespace Lifts
variable {S} (A : S.Lifts L v₀)

def turns : S.Field := fun j r f => ((∑ i, A.rise j r f i : ℤ):ℝ)/L

def error (W : S.Field) (D₀ : ℝ) :=
  ∀ j r f r' f', S.cost j r f ≠ 0 → S.cost j r' f' ≠ 0 →
    |W j r f - W j r' f' - (A.turns j r f - A.turns j r' f')| ≤ D₀

def axis : S.mix.Axis L v₀ :=
  ⟨A.start,A.finish,A.base,A.chart,A.rise,
    fun j r f h => A.short j r f ((S.live j r f).mp h)⟩

omit [Fintype C] [Fintype J] in
theorem good {W : S.Field} (he : A.error W D₀) : A.axis.error W D₀ :=
  fun j r f r' f' h h' =>
    he _ _ _ _ _ ((S.live j r f).mp h) ((S.live j r' f').mp h')

end Lifts
end Sheet
end AH.Fibre.Lane
