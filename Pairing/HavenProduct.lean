module

public import Pairing.HavenScene
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One sufficient local condition for recovery, exact weights and near independence -/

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
local notation "ℓ₁" => line r' w'

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔽₁" => g.parts ℓ₁ f₁
local notation "𝔸" => joinMoves base₀ 𝔽 S
local notation "𝔹" => joinMoves base₀ 𝔽₁ S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S
local notation "𝖡" => Socket.links C₀ ℓ₁ S
local notation "𝖦" => Assembly T' stock₀ 𝔸 (Ends.row 𝖠) (Ends.col 𝖠)
local notation "𝖧" => Assembly T' stock₀ 𝔹 (Ends.row 𝖡) (Ends.col 𝖡)

local notation "𝖣" => Socket.links D₁ ℓ₁ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑞" => binError (Fintype.card I) R K E η
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E

local notation "𝘯" => GapScales (dt (side n)*(β*U/2)) 𝐘 L h

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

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
local notation "𝚩" => (2*(𝙇+1))

local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛮" => spacetime δ t U μ β i₀ T

variable {exam : (M.frame board).Tests}
local notation "𝖣₈" => g.scene τ₀ τ₁ τ₂ φ board exam r' f₁
local notation "𝖥₈" => Scene.Verified 𝖣₈ δ t U μ β i₀

local notation "𝖦₈" => Scene.matrix 𝖣₈ δ t U μ β i₀
local notation "𝖧₈" => Prices (Scene.L 𝖣₈) (Scene.ends 𝖣₈) 𝖦₈ ρ d₈ b₇ 𝐘 ε

set_option maxHeartbeats 2100000 in
theorem exterior (hc : 𝐏) (y : 𝙏) (a : 𝑤) (hr : (∀ s ∈ stock₀, ∃ j, ρ (π (M.x j)) (π (Span.site s)) ≤ 𝙇))
    (hg : 𝘯) (h₀ : 𝛭) (ht : 𝛬 = T) (hm : (𝛮).det ≠ 0) (ho : (∀ z ∈ 𝛣, Beacon.LitAt δ t β b₇ 𝐘 k₀ 𝘉 T 𝛮 z))
    (hx : (∀ i, π (M.x i) = board.origin i)) (hd : 𝚩 ≤ d₈) (he : 𝙅 ≤ ε) :
    𝖥₈ ∧ 𝖧₈ ∧ Scene.central 𝖣₈ M.mid τ₁ ∧ Scene.anchor 𝖣₈ = T := by
  have hz := g.stable (grid₀ := grid₀) (i₀ := i₀) hc y a.bounds hr hg h₀
    (by rwa [ht]) (by rwa [ht])
  exact ⟨g.verified hc y.dates hz,g.prices hc y a hz hx hd he,g.central,ht⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
