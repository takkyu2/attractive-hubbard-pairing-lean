module

public import Pairing.GuardRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both legs of an inserted move are present in a covered region of the retained clock -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "R₀" => Ribbon S A L
local notation "π₀" => pinSlot X I

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "δ₁" => (fun b => Bin.first (A' b))
local notation "𝐽" => site δ b₀ x w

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

def encloses (G : Finset (Strip X I (side n))) (S : Finset (Coord n)) (x : X) :=
  ∀ u, Wire.zIndex n u ∈ S → (pinSlot X I u,x) ∈ covered G

omit [Nonempty J] in
theorem end_pin (hp : 𝔸₁) (hs : q₀.leg s₀) :
    ∃ u, Wire.zIndex n u ∈ b'₀.indices ∧ pinSlot X I u = s₀.hi := by
  obtain ⟨l,r,l',r',hb,hw,_,_,rfl⟩ := hp
  rcases hs with rfl|rfl
  · exact ⟨b'₀.stage r,by simpa [Bin.stage] using b'₀.slot_mem hw.a.bound,rfl⟩
  exact ⟨b'₀.stage r',by simpa [Bin.stage] using b'₀.slot_mem hw.d.bound,rfl⟩

theorem common_leg (hh : Common I T₀ q₀) (hs : q₀.leg s₀) : uncolored I T₀ s₀ := by
  have he : s₀ = q₀.upper ∨ s₀ = q₀.lower := by
    cases q₀ <;> simp only [Placed.leg,Placed.upper,Placed.lower,or_self] at hs ⊢ <;> exact hs
  rcases he with rfl|rfl
  · exact hh.upper
  exact hh.lower

theorem copy.packed (hc : 𝔹) (r : R₀)
    (hg : ∀ s ∈ G₀, uncolored I T₀ s) (hv : ∀ k, encloses G₀ S (𝐽 k)) :
    packIn G₀ V := by
  have ha := hc.spread
  obtain ⟨_,hl,ht,_,g,hg',rfl⟩ := hc
  intro q hq s hs
  obtain ⟨b,hb⟩ := ha.covers _ hq
  obtain ⟨k,_,he⟩ := hb.place r hs
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  obtain ⟨u,hu,hp⟩ := end_pin ((hg' l).same (hl.sub _) ht) hs
  have hh : Pulse.shows I T₀ s (π₀ u,s.site) := by
    refine ⟨common_leg hb.common hs,holds_iff.mpr ⟨rfl,?_⟩⟩
    change s.lo < π₀ u ∧ π₀ u ≤ s.hi
    rw [hp]
    exact ⟨s.lt,le_rfl⟩
  apply (hh.iff hg).mp
  rw [he]
  exact hv k u (hl.sub l.val hu)

theorem written.packed (h : 𝐗) (r : R₀) (r' : R₂)
    (hg : ∀ s ∈ G₀, uncolored I T₀ s)
    (hv : ∀ k, encloses G₀ S (site δ b₀ x v.1.2.2.1 k))
    (hv' : ∀ k, encloses G₀ S' (site δ δ₁ v.1.2.1 v.1.2.2.2 k)) :
    packIn G₀ V := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  intro q hq
  exact (mem_union.mp hq).elim (ha.packed r hg hv _) (hb.packed r' hg hv' _)

omit [AddCommGroup X] in
theorem witnessed (h : ∀ i ∈ Z₀, packIn G₀ (parts i)) (hq : q₀ ∈ Z₀.biUnion parts) :
    ∃ s ∈ G₀, q₀.leg s := by
  obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hq
  exact ⟨_,h i hi q₀ hq _ q₀.leg_lower,q₀.leg_lower⟩

end Passage
end AH.Census.Group.Heat.Motion
