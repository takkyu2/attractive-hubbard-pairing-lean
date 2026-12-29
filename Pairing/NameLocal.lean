module

public import Pairing.NameAssembled
public import Pairing.StreamRecover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Detection of cuts after restricting to the interior strips -/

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

variable {C₀ : Socket ι Ξ (Strip X I (side n))} {D₁ : Socket ι Ξ (Node X I (side n))}
  {stock₀ : Finset (Strip X I (side n))}
local notation "𝖠" => Socket.links C₀ ℓ Z₀
local notation "𝖡" => Socket.links C₀ ℓ' Z₀
local notation "𝖢" => Socket.links D₁ ℓ Z₀
local notation "𝖣" => Socket.links D₁ ℓ' Z₀
local notation "𝖩" => Included 𝖢 stock₀
local notation "𝖪" => Included 𝖣 stock₀
local notation "𝖿" => (fun i : 𝖩 => Ends.col 𝖠 (Subtype.val i))
local notation "𝗀" => (fun i : 𝖪 => Ends.col 𝖡 (Subtype.val i))

variable [Fintype ι]
omit [AddCommGroup X]

theorem local_cut (hd : C₀.Distinct) (hi : Injective C₀.loss)
    (hc : D₁.loss b₁ ∈ covered stock₀) :
    b₁ ∈ cuts ℓ Z₀ ↔ C₀.loss b₁ ∈ Set.range 𝖿 := by
  constructor
  · rintro ⟨i,hi',he⟩
    have hn := (Socket.uses (l := ℓ) hi').mpr (by simp [he])
    have ht : (𝖢).col ⟨i,hn⟩ ∈ covered stock₀ := by
      change D₁.down ℓ Z₀ i ∈ _
      simpa [Socket.down,hi',he] using hc
    refine ⟨⟨⟨i,hn⟩,ht⟩,?_⟩
    change C₀.down ℓ Z₀ i = C₀.loss b₁
    simp [Socket.down,hi',he]
  rintro ⟨i,he⟩
  exact (cut_loss hd hi).mpr ⟨i.val,he⟩

theorem local_cuts (hd : C₀.Distinct) (hi : Injective C₀.loss)
    (hc : ∀ b, D₁.loss b ∈ covered stock₀)
    (he : Set.range 𝖿 = Set.range 𝗀) : cuts ℓ Z₀ = cuts ℓ' Z₀ := by
  ext z
  rw [local_cut hd hi (hc z),local_cut hd hi (hc z),he]

end Passage
end AH.Census.Group.Heat.Motion
