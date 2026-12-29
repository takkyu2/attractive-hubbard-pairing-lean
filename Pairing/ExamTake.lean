module

public import Pairing.ExamLock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restrict the records of all read values to witnesses in the closed sector -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Frame
variable (L : Frame C) (T : L.Lock) {i : L.I} {y : Pick L.Y} {x : L.X}

namespace Tests
variable {L} (P : L.Tests)
local notation "E₁" => P.exam b c

def data (H : L.Ready u v p ρ B k N D b a c q)
    {h : L.I × L.I → ℝ} (hv : L.Changes h)
    (j : P.Key b c) : Data u v p b (share c a D) :=
  H.build (P.efforts j) hv

def accepted (z : L.State) := ∀ r, P.test r z
def paid (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :=
  if P.accepted (r,w,f) then L.weight r w f else 0

variable (H : L.Ready u v p ρ B k N D b a c q)
    {h : L.I × L.I → ℝ} (hv : L.Changes h)
    (r : L.Perm) (f : L.Paths) (w : L.I → Option Bool)
local notation "L₁" => P.data H hv

omit [Fintype C] in
theorem nonneg : 0 ≤ P.paid r w f := by
  unfold paid; split
  · exact L.weight_nn _ _ _
  exact le_rfl

theorem take (hw : singly w) :
    ∑ j : P.Key b c, (L₁ j).cellWeight r w f =
      if (E₁).listed L.shutState ((E₁).key (r,w,f)) then P.paid r w f else 0 := by
  let z : L.State := (r,w,f)
  have ha : L.weight r w f ≠ 0 → (E₁).allowed z := fun hn => ⟨hw,hn⟩
  refine (sum_congr rfl (fun j _ => ?_)).trans ((Exam.mass L.shutState ha).trans ?_)
  · refine (H.identity (P.efforts j) hv r w f).trans ?_
    exact if_congr (P.same (b := b) (c := c) ((E₁).witness L.shutState j) z) rfl rfl
  change (if P.accepted z ∧ (E₁).listed L.shutState ((E₁).key z) then L.weight r w f else 0) = _
  by_cases hh : P.accepted (r,w,f) <;> simp [z,paid,hh]

end Tests
end Frame
end AH.Fibre.Lane
