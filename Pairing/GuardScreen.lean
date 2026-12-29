module

public import Pairing.GuardPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Screening ordinary moves against the fixed background and reserving the outermost bins -/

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

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝐭" => Sweep.Panel.track T₀
local notation "𝔿" => Departure T₀ A δ x w b q₀
local notation "𝔾" => Spread T₀ A δ x w V

local notation "𝐀" => τ.allowed δ b₀ x w

def Touches (T : Record X (side n)) (b : Bin n) (q : Block X I n) :=
  begins b q ∨ ∃ s, q.leg s ∧ ∃ u ∈ Sweep.Panel.track T s, Wire.zIndex n u ∈ b.indices

def Screen (δ : I → X) (T : Record X (side n)) (τ : Traffic B X) (A : B → Bin n)
    (base : Finset (Block X I n)) :=
  ∀ q ∈ base, ∀ b, Touches T (A b) q → ∀ s, q.leg s → ∀ x,
    Photo.adjacent δ x s.site → τ.wall b x

def BoundaryTimes (τ : Traffic B X) (A : B → Bin n) :=
  ∀ b ∈ edgeTimes (fun i => (A i).first), ∀ x, τ.wall b x

theorem Departure.same (h : 𝔿) (r : R₀) (ht : Touches T₀ (A b') q₀) : b = b' := by
  apply of_not_not
  intro hn
  rcases ht with ⟨u,hu,hu'⟩|⟨s,hs,u,hu,hu'⟩
  · obtain ⟨v,hv,hv'⟩ := h.began
    obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
    exact disjoint_left.mp (r.fill.1.dis b b' hn) hv' hu'
  exact disjoint_left.mp (r.fill.1.dis b b' hn) (h.inside _ hs u hu) hu'

theorem Departure.vacant (h : 𝔿) (r : R₀) (ha : 𝐀) (hs : q₀.leg s₀) :
    ¬τ.wall b s₀.site := by
  obtain ⟨k,hk,hx⟩ := h.place r hs
  rw [hx]
  exact ha.2 b h.step k hk

theorem Departure.central (h : 𝔿) (ha : 𝐀) (he : BoundaryTimes τ A) :
    b ∉ edgeTimes b₀ := by
  intro hb
  exact ha.2 b h.step (A b).first (by simp) (he b hb _)

theorem Spread.screened (h : 𝔾) (r : R₀) (ha : 𝐀) (hg : Screen δ T₀ τ A base) :
    Disjoint base V ∧ Across δ T₀ V base := by
  constructor
  · apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨b,hb⟩ := h.covers _ hq'
    exact hb.vacant r ha q.leg_lower (hg q hq b (.inl hb.began) _ q.leg_lower _ (.inl rfl))
  intro q hq q' hq' s d hs hd
  obtain ⟨b,hb⟩ := h.covers _ hq
  by_cases he : Disjoint (𝐭 s) (𝐭 d)
  · exact .inl he
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp he
  have ht : Touches T₀ (A b) q' := .inr ⟨d,hd,u,hu',hb.inside _ hs u hu⟩
  exact .inr fun hx => hb.vacant r ha hs (hg _ hq' b ht _ hd _ hx)

end Passage
end AH.Census.Group.Heat.Motion
