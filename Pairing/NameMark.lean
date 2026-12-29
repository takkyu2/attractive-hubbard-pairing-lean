module

public import Pairing.NameRead
public import Pairing.StreamUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical signs can be detected among the unmatched departure strips -/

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

variable {κ : Type} {D₀' : Socket ι Ξ κ} {b₁ : Bool}
local notation "𝓕" => Socket.links D₀' ℓ Z₀
local notation "𝓕₁" => Socket.links D₀' ℓ' Z₀

omit [Fintype X] [AddCommGroup X] in
theorem cut_loss [Fintype ι] (hd : D₀'.Distinct) (hi : Injective D₀'.loss) :
    b₁ ∈ cuts ℓ Z₀ ↔ D₀'.loss b₁ ∈ Set.range (Ends.col 𝓕) := by
  constructor
  · rintro ⟨i,hi',he⟩
    have hn := (Socket.uses (l := ℓ) hi').mpr (by simp [he])
    refine ⟨⟨i,hn⟩,?_⟩
    change D₀'.down ℓ Z₀ i = _
    simp [Socket.down,hi',he]
  rintro ⟨⟨i,h⟩,he⟩
  change D₀'.down ℓ Z₀ i = _ at he
  by_cases hh : i ∈ Z₀
  · have hv := (Socket.uses hh).mp h
    rw [Socket.down,ite_eq_left hh] at he
    refine ⟨i,hh,?_⟩
    have hg := hi he
    cases hx : (ℓ i).s with
    | none => exact (hv hx).elim
    | some z => exact congrArg some (by simpa [hx] using hg)
  rw [Socket.down,ite_eq_right hh] at he
  exact (hd.front _ _ he).elim

omit [Fintype X] [AddCommGroup X] in
theorem cuts_equal [Fintype ι] (hd : D₀'.Distinct) (hi : Injective D₀'.loss)
    (he : Set.range (Ends.col 𝓕) = Set.range (Ends.col 𝓕₁)) : cuts ℓ Z₀ = cuts ℓ' Z₀ := by
  ext z
  rw [cut_loss hd hi,cut_loss hd hi,he]

end Passage
end AH.Census.Group.Heat.Motion
