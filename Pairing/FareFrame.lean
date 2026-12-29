module

public import Pairing.FareCells
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A frame of active paths before any additional background freezing -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "R₀" => Route X I A A'

open AH.Label
variable {Ω E : Type} [Fintype Ω] [Fintype E] [Fintype ι] [Fintype Y]
    {src dst : E → Ω} {o : ι → Ω} {e₀ : Y → Ω} {pins : Bool → Ω}
    {r₀ r₁ r₂ b₁ N₀ N₁ : ℕ} {q : ℝ} {d₀ ρ : Ω → Ω → ℕ}

variable (C₀ : Cells ι Y Ω)

omit [Fintype X] [Fintype B] [Fintype C] [Fintype I] in
theorem hasRoute : Nonempty (Route X I A A') := by
  let r : Trip X B C I := (0,0,(fun _ => none),fun _ => none)
  refine ⟨⟨r,?_,?_⟩⟩ <;> exact fun t => (t.property rfl).elim

def frame : Frame Ω where
  I := ι
  Y := Y
  X := R₀
  R := M.tolls.Edge
  names := inferInstance
  ends := inferInstance
  tracks := inferInstance
  pairs := inferInstance
  present := hasRoute
  origin := C₀.origin
  d := C₀.target
  G := C₀.reaches
  permit := C₀.permit
  W := M.weight
  nn := M.nonneg
  g := M.tolls.graph
  V := fun _ _ _ => 0

structure Local (M : Table δ A A' ι Y J J') (C₀ : Cells ι Y Ω)
    (src dst : E → Ω) (ρ : Ω → Ω → ℕ) (b r₀ r₁ N₀ N₁ : ℕ) : Prop where
  dist : Veil.Measure C₀.dist
  short : Veil.Measure ρ
  improve : ∀ a b, ρ a b ≤ C₀.dist a b
  pinch : ∀ z, ρ (C₀.pin z) (C₀.pin (!z)) = 0
  growth : Veil.Growth ρ b
  edge : ∀ e, C₀.dist (src e) (dst e) ≤ r₀
  degree : ∀ z x, (univ.filter fun e => endCell src dst e z = x).card ≤ N₁
  home : C₀.home + r₀ ≤ C₀.walk
  walk : C₀.walk ≤ r₁
  names : ∀ x, (univ.filter fun i => C₀.origin i = x).card ≤ N₀
  ends : ∀ x, (univ.filter fun y => C₀.target y = x).card ≤ N₀
  range : ∀ i j, M.range i j = ρ (C₀.origin i) (C₀.origin j)
  width : M.reach ≤ r₁
  permitted : ∀ i l v, M.keep i l v → C₀.permit i l

end Table
end Passage
end AH.Census.Group.Heat.Motion
