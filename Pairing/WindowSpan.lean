module

public import Pairing.WindowTake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One step closes a set of intervals under an assembled list of moves -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

def usesBlock (V : Finset (Block X I n)) (D : Ends (Strip X I (side n))) (q : Block X I n) :=
  q ∈ V ∨ ∃ k, q = .move (D.row k) (D.col k)

structure Whole (G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (D : Ends (Strip X I (side n))) : Prop where
  all : ∀ q, usesBlock V D q → ∀ s ∈ G, q.leg s → ∀ d, q.leg d → d ∈ G
  single : ∀ q, usesBlock V D q → ∀ q', usesBlock V D q' →
    ∀ s ∈ G, q.leg s → q'.leg s → q = q'

def spanOf (G₄ G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (D : Ends (Strip X I (side n))) :=
  G₄.filter fun s => s ∈ G ∨ ∃ q, usesBlock V D q ∧ q.leg s ∧ ∃ d ∈ G, q.leg d

local notation "𝒹" => usesBlock V D₃
local notation "𝓍" => spanOf stock₀ G V D₃
local notation "𝓕" => Whole stock₀ V D₃

omit [AddCommGroup X]

theorem span_sub : 𝓍 ⊆ stock₀ := filter_subset ..

theorem span_base (h : G ⊆ stock₀) : G ⊆ 𝓍 :=
  fun _ hs => mem_filter.mpr ⟨h hs,.inl hs⟩

theorem span_has (h : 𝓕) (hq : 𝒹 q₃) (hs : s₀ ∈ 𝓍) (ha : q₃.leg s₀)
    (hb : q₃.leg s₁) : s₁ ∈ 𝓍 := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h.all _ hq _ hm ha _ hb,.inr ⟨q₃,hq,hb,?_⟩⟩
  rcases hk with hk|⟨q,hq',hh,he⟩
  · exact ⟨s₀,hk,ha⟩
  rwa [h.single _ hq _ hq' _ hm ha hh]

theorem span_keep (h : 𝓕) : retained 𝓍 V :=
  fun _ hq _ hs ha _ hb => span_has h (.inl hq) hs ha hb

theorem span_link (h : 𝓕) (k : D₃.idx) : D₃.row k ∈ 𝓍 ↔ D₃.col k ∈ 𝓍 := by
  have hh : 𝒹 (.move (D₃.row k) (D₃.col k)) := .inr ⟨k,rfl⟩
  exact ⟨fun hs => span_has h hh hs (.inl rfl) (.inr rfl),
    fun hs => span_has h hh hs (.inr rfl) (.inl rfl)⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
