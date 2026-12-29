module

public import Pairing.ExamKeys
public import Pairing.BgShape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common tests on tentative closed and cut assignments in an exterior -/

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

abbrev State := L.Perm × (L.I → Option Bool) × L.Paths

def view (z : L.State) (i : L.I) := (line z.1 z.2.1 i,z.2.2 i)

def possibleState (z : L.State) := singly z.2.1 ∧ L.weight z.1 z.2.1 z.2.2 ≠ 0
def shutState (z : L.State) := z.2.1 = shut L.I

omit [Fintype C]
theorem view_inj : Injective L.view := by
  rintro ⟨r,w,f⟩ ⟨r',w',f'⟩ h
  have hh (i : L.I) : (line r w i,f i) = (line r' w' i,f' i) := congrFun h i
  refine Prod.ext (Equiv.ext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrArg Pick.y (Prod.mk.inj (hh i)).1
  · exact congrArg Pick.s (Prod.mk.inj (hh i)).1
  exact (Prod.mk.inj (hh i)).2

theorem weight_nn (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :
    0 ≤ L.weight r w f := mul_nonneg (prod_nonneg fun _ _ => L.nn _ _ _)
  (mul_nonneg (prod_nonneg fun _ _ => (L.g.range _ _ _ _ _).1) (Real.exp_pos _).le)

theorem existing (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :
    L.weight r w f ≠ 0 ↔ Background.inside L.g L.W (line r w) f univ := by
  simp only [weight,Graph.tiltFactor,Graph.factor,mul_ne_zero_iff,prod_ne_zero_iff,
    Background.inside,mem_univ,forall_const]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Real.exp_ne_zero _⟩⟩

structure Tests (L : Frame C) where
  R : Type
  rank : R → L.I → ℕ
  test : R → L.State → Prop

def Tests.exam {L : Frame C} (P : L.Tests) (b c : ℝ) :
    Exam L.I (Pick L.Y × L.X) L.State P.R where
  view := L.view
  inj := L.view_inj
  force i := ¬ L.good b c i
  rank := P.rank
  test := P.test
  allowed := L.possibleState

end Frame
end AH.Fibre.Lane
