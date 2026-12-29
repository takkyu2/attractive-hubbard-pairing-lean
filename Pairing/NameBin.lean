module

public import Pairing.ClockPanel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading a departure in its bin, without knowing the dial or the time slot -/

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

local notation "𝓒" => copy a A δ T' S t β x w z V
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

variable {pool base : Finset (Block X I n)} {q₀ : Block X I n}
  {parts' : ι → Finset (Block X I n)} {α' : ι → X} {words' : ι → Word B I}
  {track' : ι → Route X I A A'} {ℓ' : ι → Pick Ξ} {dir : Dir I}

def begins (b : Bin n) (q : Block X I n) :=
  ∃ u, q.lower.lo = pinSlot X I u ∧ Wire.zIndex n u ∈ b.indices

def sends (δ : I → X) (q : Block X I n) (d : Dir I) :=
  q.leaves.2 = near δ q.enters.2 d

structure Visible (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (V : Finset (Block X I n)) : Prop where
  source : ∀ b q, q ∈ V → begins (A b) q → q.lower.site = beforeBin A δ x w b
  moves : ∀ b d, w b = some d ↔ ∃ q ∈ V, begins (A b) q ∧ sends δ q d

omit [Fintype B] in
theorem begins.avoids (hb : begins (A b) q₀) (ha : (A b).indices ⊆ S)
    (hd : Disjoint S S') (hv : Pulse.confined I S' V) : q₀ ∉ V := by
  intro hq
  obtain ⟨u,hu,hu'⟩ := hb
  obtain ⟨v,hv,hv'⟩ := hv _ hq
  obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
  exact disjoint_left.mp hd (ha hu') hv'

theorem copy.visible (h : 𝓒) (hs : Simple δ) (hd : Disjoint S S')
    (hv : Pulse.confined I S' V') : Visible A δ x w (V ∪ V') := by
  have hl := h.2.1
  have first (b : B) (q : Block X I n) (hq : q ∈ V ∪ V') (hb : begins (A b) q) :
      q ∈ V := (mem_union.mp hq).resolve_right (hb.avoids (hl.sub _) hd hv)
  constructor
  · intro b q hq hb
    have hq' := first b q hq hb
    obtain ⟨_,_,_,hw,g,hg,rfl⟩ := h
    obtain ⟨l,_,rfl⟩ := mem_image.mp hq'
    obtain ⟨u,hu,hu'⟩ := hb
    obtain ⟨u',hv,hv'⟩ := (hg l).start
    obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
    have he : b = l.val := of_not_not fun hn =>
      disjoint_left.mp (hl.dis _ _ hn) hu' hv'
    rw [he,hg.pre hw l]
  intro b d
  rw [h.read hs]
  exact ⟨fun ⟨q,hq,hb,hv⟩ => ⟨q,mem_union_left _ hq,hb,hv⟩,
    fun ⟨q,hq,hb,hv⟩ => ⟨q,first b q hq hb,hb,hv⟩⟩

theorem written.visible (h : 𝐗) (hs : Simple δ) (hd : Disjoint S S') :
    Visible A δ x v.1.2.2.1 V ∧ Visible A' δ v.1.2.1 v.1.2.2.2 V := by
  obtain ⟨_,_,h₁,h₂,rfl⟩ := h
  exact ⟨h₁.visible hs hd h₂.inside,by rw [union_comm]; exact h₂.visible hs hd.symm h₁.inside⟩

end Passage
end AH.Census.Group.Heat.Motion
