module

public import Pairing.WindowSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recover the matching of all active legs in the untrimmed representation -/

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

local notation "𝗑" => Pulse.trim stock₀ 𝔸

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐇" => Included 𝐓 stock₀
local notation "𝐐" => (fun i : 𝐇 => Ends.col 𝖠 (Subtype.val i))
local notation "𝐑" => (fun i : 𝐇 => Ends.row 𝖠 (Subtype.val i))

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}
local notation "𝒮" => usesBlock 𝔸 𝖠
local notation "𝒯" => Whole stock₀ 𝔸 𝖠

local notation "𝓛" => Pulse.live 𝗑 𝐑 𝐐

theorem covers_leg (h : 𝐏) (hq : 𝒮 q₃) (hs : s₀ ∈ stock₀) (ha : q₃.leg s₀) :
    ∃ j, 𝓛 j = q₃ := by
  rcases hq with hq|⟨k,rfl⟩
  · exact ⟨Sum.inl ⟨q₃,Pulse.keep hq hs ha⟩,rfl⟩
  exact ⟨Sum.inr ⟨k,((h.fix.cover h.geom.shows).at_link (Z₀ := S) («ℓ» := ℓ) k.val).2⟩,rfl⟩

theorem whole (h : 𝐏) (hw : singly w) (hf : 𝓓) : 𝒯 := by
  have ht := (g.inserted h hw hf).use.build
  constructor
  · intro q hq s hs ha
    obtain ⟨j,rfl⟩ := g.covers_leg h hq hs ha
    exact ht.within j
  intro q hq q' hq' s hs ha ha'
  obtain ⟨j,rfl⟩ := g.covers_leg h hq hs ha
  obtain ⟨k,rfl⟩ := g.covers_leg h hq' hs ha'
  exact congrArg 𝓛 (ht.single j k s ha ha')

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
