module

public import Pairing.ScopeStock
public import Pairing.EditionRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reconstructing local eligibility from the same recorded threshold table -/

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
local notation "𝙘" => (fun z : Beacon.Label m X => π (Prod.snd z))

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ

variable {J₀ : ℕ} [NeZero J₀] {lot : Beacon.Bond m X → Fin J₀}
    {r₆ r₇ r₈ : ℕ} {q₉ : ℝ}
local notation "𝞤" => Beacon.readLevel (n := n) δ t U μ β b₇ 𝐘 i₀ k₀ 𝘉
local notation "𝞫" => Veil.Lens.impact ρ 𝘈 𝙘 Y₈ (r₆+r₇) r₈ q₉ 𝞤 (𝛬,lot)

variable {ans : Beacon.Bond m X → Prop} {b₉ c₉ : ℝ}
local notation "𝕭" => g.inspection 𝐄 φ U μ i₀ k₀ 𝘉 b₇ lot Y₈ π ρ board ans
local notation "𝕯" => (r',AH.Label.shut ι,f₁)
local notation "𝕴" => Frame.Tests.accepted 𝕭 𝕯

omit [Fintype J] [Fintype J']
variable [Fintype Ω]

theorem pass_recorded (hd : Veil.Measure ρ) (ht : 𝕴) (hz : 𝛣 ⊆ Y₈)
    (hk : 𝙇+1 ≤ r₆+r₇)
    (hno : ∀ i, π (M.x i) ∉ 𝞫) : (∀ z ∈ 𝛣, ∀ y, ans (z,y)) := by
  intro z he y
  have hh := hz he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  have hw : ρ (π z.2) (π (M.x i)) ≤ r₆+r₇ :=
    (hd.symm _ _).le.trans (((mem_filter.mp (mem_product.mp hi).2).2).trans hk)
  refine (g.read_recorded.mp ht z hh y).mp ?_
  exact Classical.byContradiction fun h => hno i (Veil.Lens.paid_rejection hh hw h)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
