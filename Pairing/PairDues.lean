module

public import Pairing.PairZones
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-leg contact including the instantaneous change at a source -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping


namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {x' y' : X} {w v : Word B I} {r s' : Trip X B C I}

def front (δ : I → X) (d : B → ℕ) (x : X) (r : Trip X B C I) :=
  trail δ d x r.2.2.1

def rear (δ : I → X) (d' : C → ℕ) (r : Trip X B C I) :=
  trail δ d' r.2.1 r.2.2.2

def joint (δ : I → X) (d : B → ℕ) (d' : C → ℕ) (x y : X) (r s : Trip X B C I) :=
  clear δ d x y r.2.2.1 s.2.2.1 ∧ clear δ d' r.2.1 s.2.1 r.2.2.2 s.2.2.2

def duet (δ : I → X) (d : B → ℕ) (d' : C → ℕ) (u : B → ℝ) (u' : C → ℝ)
    (x y : X) (r s : Trip X B C I) :=
  Field.dues δ u (front δ d x r) (front δ d y s) +
  Field.dues δ u' (rear δ d' r) (rear δ d' s)

def free (δ : I → X) (d : B → ℕ) (d' : C → ℕ) (u : B → ℝ) (u' : C → ℝ)
    (x y : X) (r s : Trip X B C I) :=
  joint δ d d' x y r s ∧ duet δ d d' u u' x y r s = 0

omit [Fintype X] [Fintype I]

theorem joint.flip (h : joint δ d d' x y r s') : joint δ d d' y x s' r :=
  ⟨h.1.flip,h.2.flip⟩

theorem duet_even : duet δ d d' u u' x y r s' = duet δ d d' u u' y x s' r := by
  exact congrArg₂ (·+·) (Field.dues_flip ..) (Field.dues_flip ..)

theorem duet_nn (hu : ∀ b, 0 ≤ u b) (hu' : ∀ b, 0 ≤ u' b) :
    0 ≤ duet δ d d' u u' x y r s' := add_nonneg (Field.dues_nn hu ..) (Field.dues_nn hu' ..)

theorem apart_free (h : apart δ d x y r.2.2.1 s'.2.2.1)
    (h' : apart δ d' r.2.1 s'.2.1 r.2.2.2 s'.2.2.2) :
    free δ d d' u u' x y r s' := by
  obtain ⟨ha,hb⟩ := h.free u
  obtain ⟨hc,hd⟩ := h'.free u'
  exact ⟨⟨ha,hc⟩,by rw [duet,front,front,rear,rear,hb,hd,add_zero]⟩

def one (x : X) (_ : Unit) := x
def path (w : Word B I) (_ : Unit) := w

theorem ok_free (h : ok (respect (one x') (path s'.2.2.1) δ d)
    (respect (one s'.2.1) (path s'.2.2.2) δ d') x y r) :
    free δ d d' u u' x x' r s' := by
  obtain ⟨ha,hb⟩ := free_of_safe h.1 () u
  obtain ⟨hc,hd⟩ := free_of_safe h.2 () u'
  exact ⟨⟨ha,hc⟩,by simpa only [one,path,duet,front,rear] using
    (congrArg₂ (·+·) hb hd).trans (add_zero _)⟩

end Passage
end AH.Census.Group.Heat.Motion
