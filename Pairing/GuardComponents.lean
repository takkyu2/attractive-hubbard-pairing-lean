module

public import Pairing.GuardScreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conflict tests on each route and between two routes in the two strips -/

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

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "δ₁" => (fun b => Bin.first (A' b))

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}
local notation "𝐏" => finePins I T₀
local notation "𝐐" => atPin 𝐏 (pinSlot X I u₀) x₀ q

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

local notation "𝐗" => written a a' A A' δ T₀ S S' t β x v V

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔾" => Spread T₀ A δ x w V
local notation "𝔽" => Screen δ T₀ τ A base
local notation "𝔾₂" => Screen δ T₀ τ' A' base

local notation "𝐇" => Across δ T₀ V V'
local notation "𝐐₀" => Alone δ T₀ V

local notation "𝐋" => joint δ b₀ δ₁ x y (Sigma.fst v) (Sigma.fst v')
local notation "𝐌" => permits τ τ' δ b₀ δ₁ x (Sigma.fst v)

def Segments (T : Record X (side n)) (δ : I → X) (x : X) (v : Route X I A A')
    (V : Finset (Block X I n)) :=
  ∃ U₁ U₂, Spread T A δ x v.1.2.2.1 U₁ ∧
    Spread T A' δ v.1.2.1 v.1.2.2.2 U₂ ∧ V = U₁ ∪ U₂

theorem written.segments_of (h : 𝐗) : Segments T₀ δ x v V := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  exact ⟨_,_,ha.spread,hb.spread,rfl⟩

local notation "𝐒" => Segments T₀ δ x v V
local notation "𝐒₁" => Segments T₀ δ y v' V'

theorem Segments.regions (h : 𝐒) (hq : q₀ ∈ V) : Common I T₀ q₀ ∧
    nextTo δ q₀.upper.site q₀.lower.site := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  rcases mem_union.mp hq with hs|hs
  · obtain ⟨_,hh⟩ := ha.covers _ hs
    exact ⟨hh.common,hh.hop⟩
  obtain ⟨_,hh⟩ := hb.covers _ hs
  exact ⟨hh.common,hh.hop⟩

theorem Segments.alone (h : 𝐒) (r : R₀) (r' : R₂) (hd : Disjoint S S') : 𝐐₀ := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  have hx := ha.later hb r r' hd
  intro q hq q' hq' hn
  rcases mem_union.mp hq with hq|hq <;> rcases mem_union.mp hq' with hq'|hq'
  · exact ha.alone r _ hq _ hq' hn
  · exact hx _ hq _ hq'
  · exact hx.flip _ hq _ hq'
  exact hb.alone r' _ hq _ hq' hn

theorem Segments.across (h : 𝐒) (h' : 𝐒₁) (r : R₀) (r' : R₂) (hd : Disjoint S S')
    (hc : 𝐋) : 𝐇 := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  obtain ⟨_,_,ha',hb',rfl⟩ := h'
  intro q hq q' hq'
  rcases mem_union.mp hq with hq|hq <;> rcases mem_union.mp hq' with hq'|hq'
  · exact ha.across ha' r hc.1 _ hq _ hq'
  · exact ha.later hb' r r' hd _ hq _ hq'
  · exact (ha'.later hb r r' hd).flip _ hq _ hq'
  exact hb.across hb' r' hc.2 _ hq _ hq'

theorem Segments.screened (h : 𝐒) (r : R₀) (r' : R₂) (hg : 𝔽) (hg' : 𝔾₂)
    (hp : 𝐌) : Disjoint base V ∧ Across δ T₀ V base := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  obtain ⟨hd,he⟩ := ha.screened r hp.1 hg
  obtain ⟨hd',he'⟩ := hb.screened r' hp.2 hg'
  refine ⟨disjoint_union_right.mpr ⟨hd,hd'⟩,?_⟩
  intro q hq
  exact (mem_union.mp hq).elim (he _) (he' _)

end Passage
end AH.Census.Group.Heat.Motion
