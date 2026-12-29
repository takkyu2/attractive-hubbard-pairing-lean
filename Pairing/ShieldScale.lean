module

public import Pairing.ShieldSurface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform physical and geometric input for the shield around any name -/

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

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter

structure Yard (M : Table δ A A' ι Y J J') (T : Record X (side n))
    (S₁ S₂ : Finset (Coord n)) (L : ℕ) (τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I))
    (G : Finset (Strip X I (side n))) (base : Finset (Block X I n))
    (t U μ β η : ℝ) (π : X → Ω) (ρ : Ω → Ω → ℕ) (r₁ r₂ r₃ r₄ : ℕ)
    (p : Bool → Beacon.Label m X) (Y₇ Y₅ : Finset (Coord m)) (Q : Finset (Coord n))
    (k : ℕ) (b H : ℝ) : Prop where
  dim : Fintype.card I ≤ 3
  nn : 0 ≤ M.ν
  one : M.ν ≤ 1
  chem_eq : μ = chem (Fintype.card I) t U M.ν
  strong : 1024 ≤ dilate t U
  root : 256 ≤ b
  scale_eq : b^16 = dilate t U
  lower : 1 ≤ β*scale t U/(side m:ℝ)
  upper : β*scale t U/(side m:ℝ) ≤ dilate t U
  stages : side n = side m*k
  step : 0 < k
  fine : 12*η ≤ 1
  rare : (occupiedSteps T).card ≤ L
  dates : Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k
  idle : blankEnds I T τ₁ τ₂
  pinch : ∀ b, ρ (π (p b).2) (π (p (!b)).2) = 0
  clock : ∀ b, (p b).1 ∈ Y₇
  depth : r₁+2*r₁+4096 ≤ r₂
  pos : 1 ≤ r₁
  room : ∀ i (u : Node X I (side n)), ρ (π (M.x i)) (π u.2) ≤ r₂ →
    (∃ v ∈ Y₇, rad (Beacon.bandOf m k u.1-v) < 4096) → Pulse.through G u
  time : ∀ s ∈ G, ∀ i ∈ Sweep.Panel.track T s, Wire.zIndex n i ∈ Q
  band : ∀ i, Wire.zIndex n i ∈ Q → Beacon.bandOf m k (pinSlot X I i) ∈ Y₅
  duration_le : duration Q (β*scale t U) ≤ H
  area : ∀ i, (univ.filter fun x => ρ (π (M.x i)) (π x) ≤ r₂+(2*r₁+1)+r₁).card ≤ r₄
  visits : ∀ x, (base.filter fun q => ∃ s, q.leg s ∧ s.site = x).card ≤ r₃
  surface_cost : (Y₅.card:ℝ)*r₄ ≤ dilate t U

local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

omit [Fintype J] [Fintype J'] in
theorem Yard.small (a : 𝙏) (hc : 𝐏) : |μ+U/2| ≤ t := by
  have hl : 48*degree (Fintype.card I) ≤ 𝐘 := by
    have hi : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast a.dim
    unfold degree
    linarith only [hi,a.strong]
  have hs := small_parameters hc.hop hc.attr (dilate_spec hc.hop hc.attr) a.nn a.one hl
  rw [a.chem_eq]
  exact (le_mul_of_one_le_right (abs_nonneg _) hs.1).trans hs.2.2.2

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
