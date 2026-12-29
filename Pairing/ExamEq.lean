module

public import Pairing.ExamTake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equality for closed paths and a lower submeasure for each pin orientation -/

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

variable (H : L.Ready u v p ρ B k N D b a c q)
    {h : L.I × L.I → ℝ} (hv : L.Changes h)
    (r : L.Perm) (f : L.Paths) (w : L.I → Option Bool)
local notation "L₁" => P.data H hv

theorem take_closed :
    ∑ j : P.Key b c, (L₁ j).cellWeight r (shut L.I) f = P.paid r (shut _) f := by
  refine (P.take H hv r f _ (.inl rfl)).trans ?_
  by_cases hz : P.paid r (shut L.I) f = 0
  · simp [hz]
  unfold paid at hz
  split at hz
  · rename_i hs
    exact ite_eq_left (Exam.listed_mem (H := E₁) (P := L.shutState)
      (z := (r,shut _,f)) ⟨.inl rfl,hz⟩ rfl hs)
  contradiction

theorem take_open (i : L.I) (z : Bool) :
    ∑ j : P.Key b c, (L₁ j).cellWeight r (cut i z) f ≤ P.paid r (cut i z) f := by
  refine (P.take H hv r f _ (.inr ⟨i,z,rfl⟩)).le.trans ?_
  split
  · exact le_rfl
  exact P.nonneg _ _ _

theorem live {j : P.Key b c} (hw : singly w) (he : (L₁ j).cellWeight r w f ≠ 0) :
    L.weight r w f ≠ 0 ∧ P.accepted (r,w,f) ∧
    (P.keep j).fixed = (P.pin b c (r,w,f)).fixed := by
  have hn : (if (P.keep j).agrees (line r w) f then L.weight r w f else 0) ≠ 0 :=
    fun h => he ((H.identity (P.efforts j) hv _ _ _).trans h)
  split at hn
  · rename_i ha
    exact ⟨hn,P.replay j (r,w,f) ⟨hw,hn⟩ ha⟩
  contradiction

end Tests
end Frame
end AH.Fibre.Lane
