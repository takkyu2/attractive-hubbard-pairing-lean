module

public import Pairing.ScopeImpact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Random threshold tests on physical records, with a well-defined open orientation -/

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

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛫" => Socket.links 𝐄 𝛪 univ
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛯" => spacetime δ t U μ β i₀ 𝛬

variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {r₆ r₇ r₈ : ℕ} {q₉ : ℝ}
local notation "𝞣" => Beacon.levelAt δ t β b₇ 𝐘 k₀ 𝘉
local notation "𝞤" => Beacon.readLevel (n := n) δ t U μ β b₇ 𝐘 i₀ k₀ 𝘉

variable {ans : Beacon.Bond m X → Prop} {b₉ c₉ : ℝ}
local notation "𝕯" => (r',AH.Label.shut ι,f₁)

def indicator (D : Socket ι Y (Node X I (side n))) (φ : Node X I (side n) → ℝ)
    (U μ : ℝ) (i₀ : I) (k : ℕ) (d : Beacon.Label m X → Beacon.Label m X → ℕ)
    (b : ℝ) (lot : Beacon.Bond m X → Fin J₀)
    (r : ι ≃ Y) (w : ι → Option Bool) (f : ι → Route X I A A')
    (z : Beacon.Bond m X) : Prop :=
  ∀ᶠ u in atTop, Beacon.levelAt δ t β b (dilate t U) k d
    (g.frame D φ (line r w) f univ)
    ((D.links (line r w) univ).put (g.operator D φ U μ i₀ (line r w) f univ) u) z ≤
      Veil.Gate.tick (lot z)

def inspection (D : Socket ι Y (Node X I (side n))) (φ : Node X I (side n) → ℝ)
    (U μ : ℝ) (i₀ : I) (k : ℕ) (d : Beacon.Label m X → Beacon.Label m X → ℕ)
    (b : ℝ) (lot : Beacon.Bond m X → Fin J₀) (Z : Finset (Beacon.Label m X))
    (π : X → Ω) (ρ : Ω → Ω → ℕ) (board : Cells ι Y Ω) (ans : Beacon.Bond m X → Prop) :
    (M.frame board).Tests where
  R := ↥Z × Beacon.Label m X
  rank z i := ρ (π z.1.val.2) (π (M.x i))
  test z s := g.indicator D φ U μ i₀ k d b lot s.1 s.2.1 s.2.2 (z.1.val,z.2) ↔
    ans (z.1.val,z.2)

local notation "𝕬" => g.indicator 𝐄 φ U μ i₀ k₀ 𝘉 b₇ lot
local notation "𝕭" => g.inspection 𝐄 φ U μ i₀ k₀ 𝘉 b₇ lot Y₈ π ρ board ans
local notation "𝕴" => Frame.Tests.accepted 𝕭 𝕯

omit [Fintype J] [Fintype J'] [Fintype Y] in
theorem read_closed (z : Beacon.Bond m X) :
    𝕬 r' (AH.Label.shut ι) f₁ z ↔ 𝞤 𝛬 z ≤ Veil.Gate.tick (lot z) := by
  have he (u : ℝ) : Ends.put 𝛫 𝛯 u = 𝛯 := by
    ext x y
    by_contra hx
    obtain ⟨j,_⟩ := links_only hx
    exact none_needed j
  change (∀ᶠ u in atTop, 𝞣 𝛬 (Ends.put 𝛫 𝛯 u) z ≤ _) ↔ _
  simp only [he,Filter.eventually_const,Beacon.readLevel]

omit [Fintype J] [Fintype J'] in
theorem read_recorded : 𝕴 ↔ (∀ z ∈ Y₈, ∀ y, (𝞤 𝛬 (z,y) ≤ Veil.Gate.tick (lot (z,y))) ↔ ans (z,y)) := by
  constructor
  · intro h z hz y
    exact (g.read_closed (z,y)).symm.trans (h (⟨z,hz⟩,y))
  intro h
  rintro ⟨⟨z,hz⟩,y⟩
  exact (g.read_closed (z,y)).trans (h z hz y)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
