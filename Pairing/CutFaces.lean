module

public import Pairing.CutBalance
public import Pairing.MosaicRecord

/-! # Invariance of the two occupied cut faces, including open recombinations -/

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
local notation "ℓ" => line r w

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {s₀ : Strip X I (side n)}
local notation "𝔸₁" => (g.frame 𝐄 φ (line r' w') f₁ S)
local notation "𝓓₁" => Roll.Background.inside M.tolls.graph M.weight (line r' w') f₁ S

theorem outer_span (h : 𝐏) (hw : singly w) (hw' : singly w') (hf : 𝓓) (hf' : 𝓓₁)
    (hu : S = univ) {u : Stamp (side n) (Sweep.width X I)}
    (hs : (u = τ₀ ∧ finePins I T u = none) ∨ u = τ₂) :
    Wick.Clock.onSpan (finePins I 𝐅) u x ↔ Wick.Clock.onSpan (finePins I 𝔸₁) u x := by
  have h₁ := (g.admissible h hw hf).clear
  have h₂ := (g.admissible h hw' hf').clear
  refine transport_span (T := T) paint_clock paint_clock (paint_pins h₁.bits)
    (paint_pins h₂.bits) ?_
  intro s hh hl hr
  have he : s.lo < τ₀ ∨ τ₂ ≤ s.hi := by
    rcases hs with ⟨rfl,he⟩|rfl
    · left
      apply lt_of_le_of_ne hl
      intro hn
      obtain ⟨_,_,h'⟩ := hh
      have hp := h'.first
      rw [atPin,hn,he] at hp
      contradiction
    exact .inr hr.le
  refine ⟨(g.edge_net h hw hf hh he hu).trans (g.edge_net h hw' hf' hh he hu).symm,?_⟩
  obtain ⟨_,_,hp⟩ := hh
  rcases he with he|he
  · exact .inl ((g.edge_field h hw hf hp.first (.inl he)).trans
      (g.edge_field h hw' hf' hp.first (.inl he)).symm)
  exact .inr ((g.edge_field h hw hf hp.last (.inr he)).trans
    (g.edge_field h hw' hf' hp.last (.inr he)).symm)

open AH.Mosaic.Atlas
theorem same_face (h : 𝐏) (hw : singly w) (hw' : singly w') (hf : 𝓓) (hf' : 𝓓₁)
    (hu : S = univ) {u : Fin (side n)}
    (hs : (pinSlot X I u = τ₀ ∧ T u = none) ∨ pinSlot X I u = τ₂) :
    occupied I u 𝐅 = occupied I u 𝔸₁ := by
  ext x
  simp only [occupied,mem_filter,mem_univ,true_and]
  refine g.outer_span h hw hw' hf hf' hu ?_
  simpa only [fine_slot] using hs

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
