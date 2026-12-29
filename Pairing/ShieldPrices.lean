module

public import Pairing.ShieldBoard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From common inverse bounds to both path price tests -/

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

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}
local notation "𝓜" => g.operator 𝐄 φ U μ i₀

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑞" => binError (Fintype.card I) R K E η
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙈" => (r₄*r₃+r₄*N+r₄)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙓" => Beacon.innerError (Fintype.card I) 𝙈 r₄ H₇ 𝐘 (dt (side n)*(β*U/2))

local notation "𝙄" => (2*(𝙓+𝙓+(𝐘/𝐘^800)/2))
local notation "𝙅" => (𝙄 + Photo.cost (R+R) 𝐘 + 2*𝑞 + 2*𝑞 + N*(12*η))

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}
local notation "𝚣" => Stable g 𝐄 φ U μ i₀ grid₀ p₀ Y₅ k₀ b₇ π ρ (𝙇+1)
local notation "𝚨" => M.frame board
local notation "𝚩" => (2*(𝙇+1))
local notation "𝚫" => Prices 𝚨 𝐄 𝓜 ρ d₈ b₇ 𝐘 ε

set_option maxHeartbeats 3500000 in
theorem prices (hc : 𝐏) (y : 𝙏) (a : 𝑤) (hz : 𝚣)
    (ho : (∀ i, π (M.x i) = board.origin i)) (hd : 𝚩 ≤ d₈) (he : 𝙅 ≤ ε) : 𝚫 := by
  refine ⟨g.operator_known,?_,?_⟩
  · intro r w hw hv f i S hi hf
    have h₀ := hf.sub (subset_insert i S)
    exact (g.single hc y a hv hw hi hf (hz.nonzero _ _ hw hv _ _ h₀)
      (hz.nonzero _ _ hw hv _ _ hf) (hz.reads _ _ hw hv _ _ h₀ i)).trans he
  intro r w hw hv f i j S hn hi hj hfar hf
  change d₈ < ρ (board.origin i) (board.origin j) at hfar
  rw [← ho i,← ho j] at hfar
  let q := ρ (π (M.x i)) (π (M.x j)) - d₈ - 1
  have hq : 𝙇+1 + q + (𝙇+1) < ρ (π (M.x i)) (π (M.x j)) := by
    dsimp [q]
    omega
  have hs : insert i S ⊆ insert i (insert j S) := insert_subset_insert i (subset_insert ..)
  have h₁ := hf.sub hs
  have h₂ := hf.sub (subset_insert ..)
  have h₀ := h₁.sub (subset_insert ..)
  have hp := g.crossed hc y a.bounds hv hw hn hi hj hf hq (hz.nonzero _ _ hw hv _ _ h₀)
    (hz.nonzero _ _ hw hv _ _ h₁) (hz.nonzero _ _ hw hv _ _ h₂) (hz.nonzero _ _ hw hv _ _ hf)
    (hz.reads _ _ hw hv _ _ h₀ i) (hz.reads _ _ hw hv _ _ h₀ j)
  have hh : q+1 = ρ (board.origin i) (board.origin j) - d₈ := by
    rw [← ho i,← ho j]
    dsimp [q]
    omega
  rw [hh] at hp
  exact hp

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
