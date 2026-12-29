module

public import Pairing.DriveStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compare the electronic winding with the integer lifts of the actual route words -/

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

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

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
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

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
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛯" => spacetime δ t U μ β i₀ 𝛬

local notation "𝝖" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ

variable {D₇ : ℝ}
local notation "𝔅₆" => (Fintype.card X * r₃ + Fintype.card X * N)
local notation "𝔦" => Beacon.recordedPrice X l₀ m 300 t β 𝐘 D₇ (panelPrice (Fintype.card I) 𝔅₆ (Fintype.card X) H₇ 𝐘) (Finset.card 𝛣)
local notation "𝔧" => Sweep.score δ t U μ β i₀

local notation "𝟠₀" => line r (AH.Label.shut ι)
local notation "𝟠₁" => Roll.Background.inside M.tolls.graph M.weight 𝟠₀ f₀ univ
local notation "𝟠₂" => g.frame 𝐄 φ 𝟠₀ f₀ univ
local notation "𝟠₃" => spacetime δ t U μ β i₀ 𝟠₂

local notation "𝟡₀" => ((∑ i, netChange (f₀ i) i₀ : ℤ):ℝ)
local notation "𝟡₁" => ((∑ i, netChange (f₁ i) i₀ : ℤ):ℝ)
local notation "𝟡₂" => (side l₀:ℝ)
local notation "𝟡₃" => (β * 𝔧 𝟠₂ / 𝟡₂)
local notation "𝟡₄" => (β * 𝔧 𝛬 / 𝟡₂)
local notation "𝟡₅" => (𝟡₀/𝟡₂)
local notation "𝟡₆" => (𝟡₁/𝟡₂)
local notation "𝟡₇" => (Beacon.saving l₀)

omit [Fintype J] [Fintype J']

theorem displacements (hc : 𝐏) (hf : 𝝖) (i₀ : I) :
    (∑ i, ∑ z ∈ 𝔽 i, Beacon.stride δ i₀ z) = ((∑ i, netChange (f₀ i) i₀ : ℤ):ℝ) := by
  rw [Int.cast_sum]
  exact sum_congr rfl fun i hi => (g.taken hf hi).displacement hc.simple hc.geom.disjoint i₀

set_option maxHeartbeats 3100000 in
theorem score_estimate (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hr : (∀ s ∈ stock₀, ∃ j, ρ (π (M.x j)) (π (Span.site s)) ≤ 𝙇))
    (hg : 𝘯) (h₀ : 𝛭) (hm : (𝛯).det ≠ 0) (ho : (∀ z ∈ 𝛣, Beacon.LitAt δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯 z))
    (hf : 𝟠₁) (hm' : (𝟠₃).det ≠ 0)
    (hp₀ : 𝘈 (p₀ true) (p₀ false) ≤ 2) (hD : 1 ≤ D₇) (hsp : (∀ z ∈ 𝛣, Beacon.Spaced k₀ D₇ z.1 𝛬)) :
    |𝟡₃ - 𝟡₄ - (𝟡₅ - 𝟡₆)| ≤ 𝔦 / (𝟡₂*𝟡₇) := by
  have h := g.difference hc y a hr hg h₀ hm ho hf hm' hp₀ hD hsp
  have hw : 0 < 𝟡₂ := by unfold side; positivity
  have hs : 0 < 𝟡₇ := by unfold Beacon.saving; positivity
  rw [← sub_div,← sub_div,← sub_div,abs_div,
    abs_of_pos hw,le_div_iff₀ (mul_pos hw hs),← mul_assoc,div_mul_cancel₀ _ hw.ne',
    ← mul_sub,← g.displacements hc hf,← g.displacements hc h₀]
  exact h

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
