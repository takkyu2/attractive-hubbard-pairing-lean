module

public import Pairing.FixedMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint counting boxes for any prescribed choice at distant centers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records Census.Group GibbsTrace Panel Veil QXY.Ray Filter Topology Function Spectral

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {N n m w L j r : ℕ} {δ : I → X} {t U μ β ρ p a H : ℝ} {i : I}
    {d : C → C → ℕ} {S : Finset C}

open Swarm Census.Face
variable [NeZero w] {g : Grid δ L} {U₀ : C → Finset X}
    {b : Bin n} {a₀ : Fin (side n)} {V : Finset X}

def SpreadBoxes (g : Grid δ L) (w : ℕ) [NeZero w] (d : C → C → ℕ) (r : ℕ)
    (U₀ : C → Finset X) :=
  ∀ c c', (r+1)+(r+1) < d c c' → ∀ z ∈ U₀ c, ∀ z' ∈ U₀ c', ∀ x,
    Covers g w z x → ¬Covers g w z' x

omit [Fintype X] [Fintype I]

theorem center_covered (g : Grid δ L) (w : ℕ) [NeZero w] (z : X) :
    Covers g w z z := by
  refine ⟨0,?_⟩
  have he : Cell.castBox L (0 : Torus I (4*w)) = 0 := by
    funext i
    simp [Cell.castBox]
  rw [Cell.box,he,map_zero,add_zero]

variable (h : SpreadBoxes g w d r U₀)
include h

theorem SpreadBoxes.choice (hs : farSet d r S) (f : Picks U₀ S) :
    let V := univ.image (fun c : ↥S => (f c).val)
    Swarm.Separate g w V ∧ V.card = S.card := by
  let z := fun c : ↥S => (f c).val
  have hr (c c' : ↥S) (x) (hx : Covers g w (z c) x) (hx' : Covers g w (z c') x) :
      c = c' := by
    apply Subtype.ext
    by_contra he
    exact h _ _ (hs _ c.property _ c'.property he) _ (f c).property _ (f c').property _ hx hx'
  constructor
  · intro y hy y' hy' x hx hx'
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    obtain ⟨c',_,rfl⟩ := mem_image.mp hy'
    exact congrArg z (hr c c' x hx hx')
  have hi : Injective z := by
    intro c c' he
    apply hr c c' (z c) (center_covered ..)
    rw [he]
    exact center_covered ..
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]

end AH.Sweep.Beacon
