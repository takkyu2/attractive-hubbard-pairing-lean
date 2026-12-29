module

public import Pairing.GuardOuter
public import Pairing.GuardComponents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The endpoint and central strips cannot interfere with a newly inserted ordinary step -/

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

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L
local notation "𝓘" => Within X I S τ₀ τ₁
local notation "𝓙" => Within X I S' τ₁ τ₂

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "δ₁" => (fun b => Bin.first (A' b))

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔾" => Spread T₀ A δ x w V

local notation "𝐀" => τ.allowed δ b₀ x w

local notation "𝐒" => Segments T₀ δ x v V
local notation "𝐌" => permits τ τ' δ b₀ δ₁ x (Sigma.fst v)

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}
local notation "𝔏" => Observed T₀ A
local notation "𝔐" => Observed T₀ A'
local notation "𝔒" => outsideBins T₀ A s₀
local notation "𝔔" => Pulse.shows I T₀ s₀ u₂
local notation "𝔖" => EndsOnly T₀ A A' s₀

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}
local notation "𝐻" => BoundaryTimes τ A
local notation "𝐻₁" => BoundaryTimes τ' A'

def FarFrom (T : Record X (side n)) (V : Finset (Block X I n)) (s : Strip X I (side n)) :=
  ∀ q ∈ V, ∀ d, q.leg d → Disjoint (Sweep.Panel.track T d) (Sweep.Panel.track T s)

theorem Spread.far (h : 𝔾) (ha : 𝐀) (he : 𝐻) (hs : 𝔒) : FarFrom T₀ V s₀ := by
  intro q hq d hd
  obtain ⟨b,hb⟩ := h.covers _ hq
  exact disjoint_left.mpr fun _ hu hv => hs b (hb.central ha he) _ hv (hb.inside _ hd _ hu)

theorem Segments.far (h : 𝐒) (ha : 𝐌) (he : 𝐻) (he' : 𝐻₁) (hs : 𝔖) : FarFrom T₀ V s₀ := by
  obtain ⟨_,_,h₁,h₂,rfl⟩ := h
  intro q hq
  exact (mem_union.mp hq).elim (h₁.far ha.1 he hs.1 _) (h₂.far ha.2 he' hs.2 _)

theorem on_boundary (hs : 𝔔) (r : R₀) (r' : R₂) (h₀ : 𝓘) (h₁ : 𝓙)
    (ho : 𝔏 s₀.site) (ho' : 𝔐 s₀.site)
    (ht : u₂.1 = τ₀ ∨ u₂.1 = τ₁ ∨ u₂.1 = τ₂) : 𝔖 := by
  refine ⟨boundary_outside r h₀ ho hs ?_,boundary_outside r' h₁ ho' hs ?_⟩
  · rcases ht with he|he|he <;> rw [he]
    · exact .inl le_rfl
    · exact .inr le_rfl
    exact .inr h₁.ordered
  rcases ht with he|he|he <;> rw [he]
  · exact .inl h₀.ordered
  · exact .inl le_rfl
  exact .inr le_rfl

def seenEnds (T : Record X (side n)) (A : B → Bin n) (A' : C → Bin n)
    (α : ι → X) (γ : Ξ → X) (p : Bool → X) :=
  ∀ x, x ∈ Set.range α ∨ x ∈ Set.range γ ∨ x ∈ Set.range p →
    Observed T A x ∧ Observed T A' x

variable (hg : Sockets I T₀ ports (terminals I α γ p τ₀ τ₁ τ₂))
    (r : Ribbon S A L) (r' : Ribbon S' A' L)
    (h₀ : Within X I S τ₀ τ₁) (h₁ : Within X I S' τ₁ τ₂)
    (ho : seenEnds T₀ A A' α γ p)
include hg r r' h₀ h₁ ho

theorem ends_only (i : ι) :
    EndsOnly T₀ A A' (ports.up ℓ Z₀ i) ∧ EndsOnly T₀ A A' (ports.down ℓ Z₀ i) := by
  have hh (s : Strip X I (side n)) (q : Node X I (side n)) (hs : Pulse.shows I T₀ s q)
      (ht : q.1 = τ₀ ∨ q.1 = τ₁ ∨ q.1 = τ₂)
      (hx : q.2 ∈ Set.range α ∨ q.2 ∈ Set.range γ ∨ q.2 ∈ Set.range p) :
      EndsOnly T₀ A A' s := by
    have ha := ho _ hx
    rw [← (holds_iff.mp hs.2).1] at ha
    exact on_boundary hs r r' h₀ h₁ ha.1 ha.2 ht
  rw [Socket.up,Socket.down]
  by_cases hi : i ∈ Z₀
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact ⟨hh _ _ (hg.gain _) (.inr (.inl rfl)) (.inr (.inr ⟨_,rfl⟩)),
      hh _ _ (hg.loss _) (.inr (.inl rfl)) (.inr (.inr ⟨_,rfl⟩))⟩
  rw [ite_eq_right hi,ite_eq_right hi]
  exact ⟨hh _ _ (hg.late _) (.inr (.inr rfl)) (.inr (.inl ⟨_,rfl⟩)),
    hh _ _ (hg.early _) (.inl rfl) (.inl ⟨_,rfl⟩)⟩

end Passage
end AH.Census.Group.Heat.Motion
