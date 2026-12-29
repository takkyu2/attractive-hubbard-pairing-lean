module

public import Pairing.WindowWhole
public import Pairing.WindowEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common finite inventory for both sides of one insertion -/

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
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}
local notation "𝒲" => spanOf stock₀ G 𝔸 𝖠

local notation "𝓚" => ClosedHere 𝒲 𝔸 𝐓
local notation "𝓘" => blankEnds I T τ₁ τ₂

local notation "𝔓" => insert i S
local notation "𝔊" => joinMoves base₀ 𝔽 𝔓
local notation "𝔉" => Socket.links C₀ ℓ 𝔓
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓
local notation "𝔎" => ClosedHere 𝒲 𝔊 𝔑

omit [AddCommGroup X] [Fintype Y] in
theorem add_links (ha : (∀ s, Socket.owns C₀ id ℓ i s → s ∈ G)) (he : (∀ k, (𝖠).row k ∈ G ↔ (𝖠).col k ∈ G)) : (∀ k, (𝔉).row k ∈ G ↔ (𝔉).col k ∈ G) := by
  rintro ⟨j,hj⟩
  change C₀.up ℓ 𝔓 j ∈ G ↔ C₀.down ℓ 𝔓 j ∈ G
  by_cases hn : j = i
  · subst j
    exact iff_of_true (ha _ (C₀.owners id hj).1) (ha _ (C₀.owners id hj).2)
  have hs : j ∈ 𝔓 ↔ j ∈ S := by simp [hn]
  have hm : Socket.needed ℓ S j := by rwa [Socket.needed,← hs]
  simp only [Socket.up,Socket.down,hs]
  exact he ⟨j,hm⟩

omit [Fintype ι] [Fintype Y] in
theorem add_moves (hk : retained G 𝔸) (hp : packIn G (𝔽 i)) : retained G 𝔊 := by
  intro q hq s hs ha d hd
  rcases mem_union.mp hq with h|h
  · exact hk _ (mem_union.mpr (.inl h)) s hs ha _ hd
  obtain ⟨j,hj,h'⟩ := mem_biUnion.mp h
  rcases mem_insert.mp hj with rfl|hj
  · exact hp _ h' _ hd
  exact hk _ (mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,hj,h'⟩))) s hs ha _ hd

theorem both (h : 𝐏) (hw : singly w) (hf : 𝓓) (hb : 𝓘)
    (hs : G ⊆ stock₀) (ha : (∀ s, Socket.owns C₀ id ℓ i s → s ∈ G)) (hp : packIn G (𝔽 i)) : 𝓚 ∧ 𝔎 := by
  have h₀ := g.whole h hw hf
  have hk := span_keep (G := G) h₀
  have hl := span_link (G := G) h₀
  refine ⟨g.closed_of h span_sub hb hk hl,g.closed_of h span_sub hb ?_ ?_⟩
  · exact g.add_moves hk (fun q hq s hd => span_base hs (hp q hq s hd))
  exact add_links (fun s hx => span_base hs (ha s hx)) hl

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
