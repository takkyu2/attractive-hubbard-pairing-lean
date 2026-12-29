module

public import Pairing.FibreDeck
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating the record while retaining the actual table and the flags -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

def idx (l : M.I → Pick M.Y) (t : M.Table) (z : M.Flags) : M.Index :=
  (t,z,snap (M.hidden t z) l)

def event (r : M.Perm) (w : M.I → Option Bool) (F : M.Table → M.Flags → ℝ) :=
  raw M.K w r * ∑ t, M.price t * ∑ z, M.reading t z (line r w) * F t z

theorem unravel (r : M.Perm) {w : M.I → Option Bool} (hw : singly w)
    (F : M.Index → ℝ) :
    ∑ x, M.rate x * (raw (M.kernel x) w r * F x) =
      M.event r w (fun t z => F (M.idx (line r w) t z)) := by
  rw [Fintype.sum_prod_type,event,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [rate,kernel,mul_assoc,← mul_sum]
  rw [locked_sum (M.hidden t z) (M.reading t z) r w (fun k => F (t,z,k))
    (fun hp => M.g.piece_nn _ _ _ _ _ _ (M.bound r w hw hp) z)
    (fun l l' he => M.g.piece_eq _ _ M.reads he)]
  unfold idx
  ring

theorem raw_nn (r : M.Perm) (w : M.I → Option Bool) : 0 ≤ raw M.K w r :=
  prod_nonneg fun _ _ => M.terms.nonneg _ _ _

end Deck
end AH.Fibre
