module

public import Pairing.NameCentre
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reconstructing the assignment, signs and individual move sets -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {pool base : Finset (Block X I n)} {q₀ : Block X I n}
  {parts' : ι → Finset (Block X I n)} {α' : ι → X} {words' : ι → Word B I}
  {track' : ι → Route X I A A'} {ℓ' : ι → Pick Ξ} {dir : Dir I}
local notation "𝕍" => (Finset.biUnion Z₀ parts)
local notation "𝕍₁" => (Finset.biUnion Z₀ parts')

local notation "𝔼" => (𝕍 = 𝕍₁)
local notation "𝗖" => (cuts ℓ Z₀ = cuts ℓ' Z₀)

namespace Chart
variable (g : Chart A A' δ α γ p ℓ track parts Z₀)
  (g' : Chart A A' δ α γ p ℓ' track' parts' Z₀)
include g

theorem distinct (hi : o ∈ Z₀) (hj : o' ∈ Z₀) (hn : o ≠ o') :
    Disjoint (parts o) (parts o') := by
  refine disjoint_left.mpr fun q hq hq' => ?_
  rcases g.covers o hi q hq with ⟨b,hb⟩|⟨b,hb⟩
  · exact g.front.apart o hi o' hj hn b
      (((g.visible o hi).1.source b q hq hb).symm.trans ((g.visible o' hj).1.source b q hq' hb))
  exact g.rear.apart o hi o' hj hn b
    (((g.visible o hi).2.source b q hq hb).symm.trans ((g.visible o' hj).2.source b q hq' hb))

include g'
theorem subset (he : 𝔼) (hc : 𝗖) (hi : o ∈ Z₀) : parts o ⊆ parts' o := by
  intro q hq
  rcases g.covers o hi q hq with ⟨b,hb⟩|⟨b,hb⟩
  · exact g.front.piece g'.front hi he rfl hb hq
  exact g.rear.piece g'.rear hi he (g.second g' he hc hi) hb hq

theorem recover (he : 𝔼) (hc : 𝗖) (hi : o ∈ Z₀) (hj : Injective γ) :
    ℓ o = ℓ' o ∧ parts o = parts' o := by
  have h₂ := g.second g' he hc hi
  have hw : (track o).1.2.2.2 = (track' o).1.2.2.2 := g.rear.agree g'.rear hi he h₂
  have hy : (ℓ o).y = (ℓ' o).y := by
    have ha := g.right o hi
    rw [hw,h₂,g'.right o hi] at ha
    exact hj (by simpa using ha.symm)
  have hs := g.mark g' he hc hi
  refine ⟨?_,Subset.antisymm (g.subset g' he hc hi) (g'.subset g he.symm hc.symm hi)⟩
  cases hx : ℓ o
  cases hy' : ℓ' o
  rw [hx,hy'] at hy hs
  exact congrArg₂ Pick.mk hy hs

end Chart

end Passage
end AH.Census.Group.Heat.Motion
