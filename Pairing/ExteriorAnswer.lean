module

public import Pairing.ExteriorPort
public import Pairing.ScopeTest

/-! # All inverse tests can be read from a full output without knowing the assigned rows -/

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

variable {s₀ : Strip X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
    {Y₇ Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {b₇ H₇ : ℝ}

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
local notation "𝛪" => line r w
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₀ univ
local notation "𝕬" => g.indicator 𝐄 φ U μ i₀ k₀ dist b₇ lot
local notation "𝕭" => g.inspection 𝐄 φ U μ i₀ k₀ dist b₇ lot Y₈ π ρ board ans
local notation "𝕯" => (r,w,f₀)
local notation "𝕴" => Frame.Tests.accepted 𝕭 𝕯

def measureAt (δ : I → X) (t U μ β : ℝ) (i₀ : I) (k : ℕ)
    (d : Beacon.Label m X → Beacon.Label m X → ℕ) (b : ℝ) (lot : Beacon.Bond m X → Fin J₀)
    (p : Bool → X) (τ₁ : Stamp (side n) (Sweep.width X I)) (mode : Option Bool)
    (T : Record X (side n)) (z : Beacon.Bond m X) : Prop :=
  ∀ᶠ u in atTop, Beacon.levelAt δ t β b (dilate t U) k d T
    (openMatrix (fun z => (τ₁,p (!z))) (fun z => (τ₁,p z)) mode
      (spacetime δ t U μ β i₀ T) u) z ≤ Veil.Gate.tick (lot z)

local notation "𝕰" => measureAt δ t U μ β i₀ k₀ dist b₇ lot (Table.mid M) τ₁ mode₀ 𝛬

omit [Fintype Y] in
theorem indicator_full (hw : singly w) (hg : gateUsed w univ mode₀) (z : Beacon.Bond m X) :
    𝕬 r w f₀ z ↔ 𝕰 z := by
  unfold indicator
  simp only [full_put hw hg]
  rfl

theorem acceptance_full (hw : singly w) (hg : gateUsed w univ mode₀) :
    𝕴 ↔ ∀ z ∈ Y₈, ∀ y, 𝕰 (z,y) ↔ ans (z,y) := by
  constructor
  · intro h z hz y
    exact (g.indicator_full hw hg (z,y)).symm.trans (h (⟨z,hz⟩,y))
  rintro h ⟨⟨z,hz⟩,y⟩
  exact (g.indicator_full hw hg (z,y)).trans (h z hz y)

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
