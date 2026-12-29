module

public import Pairing.ShieldSingle
public import Pairing.EndsCross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All rows, columns and perimeter labels lie within the same coarse radius -/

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
local notation "a₀" => M.a i l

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

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}
local notation "𝒱" => Pulse.trim G 𝔸
local notation "𝒾" => Included 𝐓 G
local notation "𝒶" => (fun q : 𝒾 => Ends.row 𝖠 (Subtype.val q))
local notation "𝒸" => (fun q : 𝒾 => Ends.col 𝖠 (Subtype.val q))
local notation "𝒁" => InteriorMove δ t U μ β T 𝐅 G 𝒱 𝐓 𝒶 𝒸 L

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

local notation "𝘦" => Pulse.array 𝐅 G 𝒱 𝒶 𝒸
local notation "𝘨" => lines δ t U μ β 𝐅

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙜" => (π (M.x i))

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)

local notation "𝚊" => origin 𝘨 𝘦
local notation "𝚋" => position 𝘨 𝘦

omit [Fintype J] [Fintype J'] [Fintype Y] in
theorem touch_radius (h₁ : 𝒁) (hg : (∀ s ∈ G, ρ 𝙜 (π s.site) ≤ 𝙇)) : (∀ x, Beacon.touches k₀ 𝚊 𝚋 𝙉 x → ρ 𝙜 (π (Prod.snd x)) ≤ 𝙇+1) := by
  intro z hz
  rcases hz with hz|⟨k,rfl⟩|⟨k,rfl⟩
  · exact (mem_filter.mp (mem_product.mp hz).2).2
  · have hh : 𝚊 k ∈ Set.range 𝚊 := ⟨k,rfl⟩
    obtain ⟨s,hs,he,_⟩ := h₁.use.build.outside hh
    exact (show ρ 𝙜 (π (𝚊 k).2) ≤ 𝙇 by rw [← he]; exact hg _ hs).trans (Nat.le_add_right ..)
  have hh : 𝚋 k ∈ Set.range 𝚋 := ⟨k,rfl⟩
  rw [h₁.use.build.cols] at hh
  obtain ⟨s,hs,he⟩ := hh
  have ha := (holds_iff.mp he).1
  exact (show ρ 𝙜 (π (𝚋 k).2) ≤ 𝙇 by rw [← ha]; exact hg _ hs).trans (Nat.le_add_right ..)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
