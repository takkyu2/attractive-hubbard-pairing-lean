module

public import Pairing.WindowSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutting at the idle row makes edge and interior membership agree at every open row -/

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
local notation "𝒞" => ClosedHere G 𝔸 𝐓

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}


def blankEnds (I : Type) [Fintype I] (T : Record X (side n))
    (v w : Stamp (side n) (Sweep.width X I)) :=
  finePins I T v = none ∧ finePins I T w = none

theorem blank_idle (u v : Fin (side n)) :
    blankEnds I T (Sweep.tick (Sweep.width X I) u) (Sweep.tick (Sweep.width X I) v) :=
  ⟨fine_blank ..,fine_blank ..⟩

theorem internal_of_edge (hg : ∀ s ∈ G, uncolored I T s)
    (he : Pulse.edge G w₀) (ht : finePins I T w₀.1 = none) : w₀ ∈ covered G := by
  obtain ⟨s,hs,hx,hl,hr⟩ := he
  have hn : s.lo ≠ w₀.1 := by
    intro ha
    obtain ⟨p,q,hp⟩ := hg s hs
    have ht' := hp.first
    rw [atPin,ha,ht] at ht'
    contradiction
  exact ⟨s,hs,holds_iff.mpr ⟨hx,lt_of_le_of_ne hl hn,hr⟩⟩

local notation "𝓘" => blankEnds I T τ₁ τ₂

omit [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] [Fintype Y] in
theorem open_idle (hb : 𝓘) (k : (𝐓).idx) : finePins I T ((𝐓).row k).1 = none := by
  change finePins I T ((𝐄).up ℓ S k.val).1 = none
  unfold Socket.up
  split
  · exact hb.1
  exact hb.2

theorem closed_of (h : 𝐏) (hs : G ⊆ stock₀) (hb : 𝓘) (hk : retained G 𝔸)
    (hl : ∀ k, (𝖠).row k ∈ G ↔ (𝖠).col k ∈ G) : 𝒞 := by
  have hg := fun s ha => h.fix.gaps s (hs ha)
  have hc (k : (𝐓).idx) : (𝐓).row k ∈ covered G ↔ (𝐓).col k ∈ covered G := by
    have ha := h.geom.shows.ends (Z := S) («ℓ» := ℓ) k
    exact (ha.1.iff hg).trans ((hl k).trans (ha.2.iff hg).symm)
  exact ⟨hk,fun k he => (hc k).mp (internal_of_edge hg he (open_idle hb k)),
    fun k => (hc k).mpr⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
