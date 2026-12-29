module

public import Pairing.NameLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Injectivity survives cutting the record down to the comparison volume -/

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
local notation "𝔼" => Pulse.separate base₀ 𝔽 S
local notation "𝔼₁" => Pulse.separate base₀ 𝔽₁ S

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
local notation "𝓡" => InteriorMove δ t U μ β T T' stock₀ 𝗑 𝖢 𝗋 𝖿 L
local notation "𝓡₁" => InteriorMove δ t U μ β T T' stock₀ 𝗒 𝖣 𝗌 𝗀 L

omit [Fintype ι] [Fintype Y] in
theorem regain (ha : 𝔼) : Disjoint base₀ 𝕆 := by
  apply disjoint_left.mpr
  intro q hq hv
  obtain ⟨i,hi,hq'⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (ha.1 i hi) hq hq'

omit [Fintype ι] [Fintype Y] in
theorem trimmed (ha : 𝔼) (hb : 𝔼₁) (he : 𝗑 = 𝗒)
    (hu : ∀ z ∈ 𝕆, ∃ s ∈ stock₀, z.leg s) (hv : ∀ z ∈ 𝕆₁, ∃ s ∈ stock₀, z.leg s) :
    𝕆 = 𝕆₁ := by
  ext z
  constructor
  · intro hz
    have hh : z ∈ 𝗑 := trim_mem.mpr ⟨mem_union_right _ hz,hu z hz⟩
    rw [he] at hh
    exact (mem_union.mp (trim_mem.mp hh).1).resolve_left (disjoint_left.mp (g.regain ha).symm hz)
  intro hz
  have hh : z ∈ 𝗒 := trim_mem.mpr ⟨mem_union_right _ hz,hv z hz⟩
  rw [← he] at hh
  exact (mem_union.mp (trim_mem.mp hh).1).resolve_left (disjoint_left.mp (g.regain hb).symm hz)

set_option maxHeartbeats 700000 in
theorem interior (hr : M.tolls.short) (hw : singly w) (hw' : singly w')
    (hf : 𝓓) (hf' : 𝓓₁) (hs : Simple δ) (hd : Disjoint S₁ S₂)
    (hj : Injective M.y) (hc : C₀.Distinct) (hl : Injective C₀.loss)
    (hk : ∀ b, D₁.loss b ∈ covered stock₀)
    (ha : 𝔼) (hb : 𝔼₁) (hu : 𝓡) (hv : 𝓡₁)
    (ht : ∀ z ∈ 𝕆, ∃ s ∈ stock₀, z.leg s) (ht' : ∀ z ∈ 𝕆₁, ∃ s ∈ stock₀, z.leg s)
    (hu₀ : ∀ q ∈ 𝗑, openHop δ T q) (hv₀ : ∀ q ∈ 𝗒, openHop δ T q) :
    ∀ i ∈ S, ℓ i = ℓ₁ i ∧ f₀ i = f₁ i := by
  have h₁ := hu.use.build
  have h₂ := hv.use.build
  have h₃ : guarded δ T 𝗑 𝗋 𝖿 := hu.use.reverse
  have h₄ : guarded δ T 𝗒 𝗌 𝗀 := hv.use.reverse
  have he := h₁.known h₂ (h₃.copy hu.use.clock) (h₄.copy hv.use.clock)
    (fun q hq => (hu₀ q hq).copy hu.use.clock) (fun q hq => (hv₀ q hq).copy hv.use.clock)
  have he' := g.trimmed ha hb he ht ht'
  have hc' : cuts ℓ S = cuts ℓ₁ S := by
    rw [he] at h₁
    exact local_cuts hc hl hk (Set.Subset.antisymm (h₁.lost h₂) (h₂.lost h₁))
  exact fun _ hi => g.decode hr hw hw' hf hf' hs hd hj he' hc' hi

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
