module

public import Pairing.NameInterior
public import Pairing.NamePaint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equality of two physical pin records recovers a full labelled configuration -/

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
local notation "u₀" => M.u

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "ℓ₁" => line r' w'
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S
local notation "𝓓₁" => Roll.Background.inside M.tolls.graph M.weight ℓ₁ f₁ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔽₁" => g.parts ℓ₁ f₁
local notation "𝕆" => g.pool ℓ f₀ S
local notation "𝕆₁" => g.pool ℓ₁ f₁ S
local notation "𝔸" => joinMoves base₀ 𝔽 S
local notation "𝔹" => joinMoves base₀ 𝔽₁ S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S
local notation "𝖡" => Socket.links C₀ ℓ₁ S

local notation "𝖢" => Socket.links D₁ ℓ S
local notation "𝖣" => Socket.links D₁ ℓ₁ S
local notation "𝖫" => Included 𝖢 stock₀
local notation "𝖭" => Included 𝖣 stock₀
local notation "𝖿" => (fun i : 𝖫 => Ends.col 𝖠 (Subtype.val i))
local notation "𝗀" => (fun i : 𝖭 => Ends.col 𝖡 (Subtype.val i))
local notation "𝗋" => (fun i : 𝖫 => Ends.row 𝖠 (Subtype.val i))
local notation "𝗌" => (fun i : 𝖭 => Ends.row 𝖡 (Subtype.val i))
local notation "𝗑" => Pulse.trim stock₀ 𝔸
local notation "𝗒" => Pulse.trim stock₀ 𝔹

local notation "𝓎" => g.frame D₁ φ ℓ f₀ S
local notation "𝓏" => g.frame D₁ φ ℓ₁ f₁ S

local notation "𝔗" => InteriorMove δ t U μ β T 𝓎 stock₀ 𝗑 𝖢 𝗋 𝖿 L
local notation "𝔘" => InteriorMove δ t U μ β T 𝓏 stock₀ 𝗒 𝖣 𝗌 𝗀 L
local notation "𝓤" => Usable I T stock₀ C₀ D₁ ℓ base₀ 𝔽 φ S
local notation "𝓥" => Usable I T stock₀ C₀ D₁ ℓ₁ base₀ 𝔽₁ φ S

set_option maxHeartbeats 950000 in
theorem inject (hr : M.tolls.short) (hw : singly w) (hw' : singly w')
    (hf : 𝓓) (hf' : 𝓓₁) (hs : Simple δ) (hd : Disjoint S₁ S₂)
    (hj : Injective M.y) (hc : C₀.Distinct) (hl : Injective C₀.loss)
    (hk : ∀ b, D₁.loss b ∈ covered stock₀)
    (ha : 𝓤) (hb : 𝓥) (hu : 𝔗) (hv : 𝔘)
    (ht : ∀ z ∈ 𝕆, ∃ s ∈ stock₀, z.leg s) (ht' : ∀ z ∈ 𝕆₁, ∃ s ∈ stock₀, z.leg s)
    (hu₀ : ∀ q ∈ 𝗑, Common I T q ∧ nextTo δ q.upper.site q.lower.site)
    (hv₀ : ∀ q ∈ 𝗒, Common I T q ∧ nextTo δ q.upper.site q.lower.site)
    (he : 𝓎 = 𝓏) (hS : S = univ) : r = r' ∧ w = w' ∧ f₀ = f₁ := by
  have ha' := fun q hq => (hu₀ q hq).1.hop hs (hu₀ q hq).2 (hu.use.rate _ hq)
  have hb' := fun q hq => (hv₀ q hq).1.hop hs (hv₀ q hq).2 (hv.use.rate _ hq)
  rw [he] at hu
  have he' := g.interior hr hw hw' hf hf' hs hd hj hc hl hk ha.disjoint hb.disjoint hu hv ht ht' ha' hb'
  subst S
  obtain ⟨he₁,hf₁⟩ := full he'
  exact ⟨(line_eq he₁).1,(line_eq he₁).2,hf₁⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
