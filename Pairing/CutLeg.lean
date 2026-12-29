module

public import Pairing.GuardPack

/-! # The two cut faces lie beyond every move of a substituted route -/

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
    {g : Steps w → Block X I n} {z : Slots A w}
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

local notation "𝐗" => written a a' A A' δ T₀ S S' t β x v V

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔸" => Pulse.Jump j S T b'₀ c' d'₀ h i' q₀
local notation "𝔸₁" => Pulse.Jump j S T₀ b'₀ c' d'₀ h i' q₀
local notation "𝔹" => copy a A δ T₀ S t β x w z V

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}

variable {G₀ : Finset (Strip X I (side n))}

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}

omit [Nonempty J] in
theorem jump_limits (hp : 𝔸₁) (hs : q₀.leg s₀) :
    (∃ u, Wire.zIndex n u ∈ b'₀.indices ∧ pinSlot X I u = s₀.lo) ∧
    (∃ u, Wire.zIndex n u ∈ b'₀.indices ∧ pinSlot X I u = s₀.hi) := by
  refine ⟨?_,end_pin hp hs⟩
  obtain ⟨l,r,l',r',hb,hw,_,_,rfl⟩ := hp
  rcases hs with rfl|rfl
  · exact ⟨b'₀.stage l,by simpa [Bin.stage] using b'₀.slot_mem (hw.a.lt.trans hw.a.bound),rfl⟩
  exact ⟨b'₀.stage l',by simpa [Bin.stage] using b'₀.slot_mem (hw.d.lt.trans hw.d.bound),rfl⟩

theorem copy.limits (hc : 𝔹) (he : Within X I S τ₀ τ₁)
    (hq : q₀ ∈ V) (hs : q₀.leg s₀) : τ₀ ≤ s₀.lo ∧ s₀.hi < τ₁ := by
  obtain ⟨_,hl,ht,_,g',hg,rfl⟩ := hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := jump_limits ((hg l).same (hl.sub _) ht) hs
  rw [← hu',← hv']
  exact ⟨((he.exacts _).mp (hl.sub _ hu)).1,((he.exacts _).mp (hl.sub _ hv)).2⟩

theorem written.limits (hc : 𝐗) (he : Within X I S τ₀ τ₁) (hl : Within X I S' τ₁ τ₂)
    (hq : q₀ ∈ V) (hs : q₀.leg s₀) : τ₀ ≤ s₀.lo ∧ s₀.hi < τ₂ := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hc
  rcases mem_union.mp hq with hp|hp
  · obtain ⟨h₁,h₂⟩ := ha.limits he hp hs
    exact ⟨h₁,h₂.trans_le hl.ordered⟩
  obtain ⟨h₁,h₂⟩ := hb.limits hl hp hs
  exact ⟨he.ordered.trans h₁,h₂⟩

end Passage
end AH.Census.Group.Heat.Motion
