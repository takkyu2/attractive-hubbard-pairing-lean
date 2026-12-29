module

public import Pairing.HavenStable
public import Pairing.Scene
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Electronic exteriors from two bands of recorded trajectories -/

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
local notation "𝖩" => guarded δ T' 𝔸 (Ends.row 𝖠) (Ends.col 𝖠)

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}
local notation "𝚣" => Stable g 𝐄 φ U μ i₀ grid₀ p₀ Y₅ k₀ b₇ π ρ (𝙇+1)

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ

variable {exam : (M.frame board).Tests}

def scene (τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)) (φ : Node X I (side n) → ℝ)
    (board : Cells ι Y Ω) (exam : (M.frame board).Tests)
    (r₀ : ι ≃ Y) (f : ι → Route X I A A') : Scene Ω X I n where
  L := M.frame board
  ends := terminals I M.x M.y M.mid τ₀ τ₁ τ₂
  record := g.frame (terminals I M.x M.y M.mid τ₀ τ₁ τ₂) φ
  tests := exam
  start := r₀
  initial := f

local notation "𝖩₀" => g.scene τ₀ τ₁ τ₂ φ board exam r' f₁
local notation "𝖰₀" => Scene.Verified 𝖩₀ δ t U μ β i₀

omit [Fintype J] [Fintype J']

theorem central : Scene.central 𝖩₀ M.mid τ₁ :=
  ⟨fun _ => rfl,fun _ => rfl⟩

set_option maxHeartbeats 2100000 in
theorem verified (hc : 𝐏) (hd : 𝙛) (hz : 𝚣) : 𝖰₀ := by
  refine ⟨(planes hc hd).toDistinct.lift,g.operator_known,?_,?_,?_⟩
  · intro r w f
    have he : sameClock T 𝛬 := paint_clock
    have he' : sameClock T (g.frame 𝐄 φ (line r w) f univ) := paint_clock
    exact fun j x => (he j x).symm.trans (he' j x)
  · intro r w f r' w' f' hw hw' hf hf' he
    exact g.undo hc hw hw' hf hf' he rfl
  intro r w f hw hf S
  have hv : Socket.viable M.weight (line r w) :=
    fun i => ⟨f i,hf.1 i (mem_univ i)⟩
  exact hz.nonzero _ _ hw hv _ _ (Roll.Background.inside.sub hf (subset_univ S))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
