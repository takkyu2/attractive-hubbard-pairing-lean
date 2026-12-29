module

public import Pairing.NameChart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Which name carries a prescribed cut is forced by the first half -/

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

def cuts (ℓ : ι → Pick Ξ) (Z : Finset ι) : Set Bool :=
  {z | ∃ i ∈ Z, (ℓ i).s = some z}

namespace Chart
variable (g : Chart A A' δ α γ p ℓ track parts Z₀)
  (g' : Chart A A' δ α γ p ℓ' track' parts' Z₀)
include g g'

theorem first (he : 𝔼) (hi : o ∈ Z₀) : (track o).1.1 = (track' o).1.1 := by
  have hw : (track o).1.2.2.1 = (track' o).1.2.2.1 := g.front.agree g'.front hi he rfl
  have ha := g.left o hi
  rw [hw,g'.left o hi] at ha
  simpa using ha.symm

theorem carrier (he : 𝔼) (hc : cuts ℓ Z₀ = cuts ℓ' Z₀) (hi : o ∈ Z₀)
    {z : Bool} (hz : (ℓ o).s = some z) : (ℓ' o).s = some z := by
  have hh : z ∈ cuts ℓ' Z₀ := hc ▸ (show z ∈ cuts ℓ Z₀ from ⟨o,hi,hz⟩)
  obtain ⟨j,hj,hj'⟩ := hh
  have ha := g.gate o hi
  have hb := g'.gate j hj
  rw [hz,middle] at ha
  rw [hj',middle] at hb
  have hx : (track' o).1.1 = (track' j).1.1 :=
    (g.first g' he hi).symm.trans (ha.1.trans hb.1.symm)
  have ho : o = j := of_not_not fun hn =>
    (g'.common _ hi _ hj hn).1.finish (g'.left _ hi) (g'.left _ hj) hx
  rwa [ho]

theorem mark (he : 𝔼) (hc : cuts ℓ Z₀ = cuts ℓ' Z₀) (hi : o ∈ Z₀) :
    (ℓ o).s = (ℓ' o).s := by
  cases hz : (ℓ o).s with
  | some z => exact (g.carrier g' he hc hi hz).symm
  | none =>
    cases hz' : (ℓ' o).s with
    | none => rfl
    | some z => exact hz.symm.trans (g'.carrier g he.symm hc.symm hi hz')

theorem second (he : 𝔼) (hc : cuts ℓ Z₀ = cuts ℓ' Z₀) (hi : o ∈ Z₀) :
    (track o).1.2.1 = (track' o).1.2.1 := by
  have ha := g.gate o hi
  have hb := g'.gate o hi
  rw [g.mark g' he hc hi,g.first g' he hi] at ha
  cases hz : (ℓ' o).s <;> rw [hz,middle] at ha hb
  · exact ha.symm.trans hb
  exact ha.2.trans hb.2.symm

end Chart

end Passage
end AH.Census.Group.Heat.Motion
