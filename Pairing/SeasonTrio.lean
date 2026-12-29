module

public import Pairing.SeasonIssues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The prescribed price for all motion and separation tests on all readings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘏₅" => (z₀ = 𝘏₁ ∨ z₀ = 𝘏₂ ∨ z₀ = 𝘏₃)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

local notation "𝘜₂" => (fun c₉ => confined (Parcel.home (𝑎₅ B₉ c₉)) I (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ z₀ (𝑎₅ (r+pad m) c₉))

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}
local notation "𝘜₆" => (gapRadius I m σ)

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝘝₃" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ CheckKind.detected G (𝑎₅ r c₉) (𝑎₅ r c₉) (𝘜₂ c₉) T₇ (CheckKind.pair 𝘜₆))
local notation "𝘝₄" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ CheckKind.detected G (P₇ c₉) (𝑎₅ r c₉) (𝘜₂ c₉) T₇ (CheckKind.probe 𝘜₆))

local notation "𝘝₆" => (stableTrip m σ 𝘒₁ (𝘒₃ ∘ 𝘑₇) (I := I))
local notation "𝘝₇" => (stableTrip m σ 𝘒₂ (𝘒₃ ∘ 𝘑₈) (I := I))
local notation "𝘝₉" => (fun c₉ => flagged 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ z₀ (𝑎₅ (r+pad m) c₉) (fun g₇ j₇ => ¬(𝘝₆ g₇ ∧ 𝘝₇ j₇)))
local notation "𝘞₀" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ CheckKind.detected G (𝑎₅ r c₉) (𝑎₅ r c₉) (𝘝₉ c₉) T₇ CheckKind.single)

variable {p₈ : ℝ}
local notation "𝘞₃" => (Review I m σ D₈ K₃ v r u₈ p₈)
local notation "𝘞₄" => (watchMetric I d)
local notation "𝘞₅" => (tripleSet 𝘝₃ 𝘝₄ 𝘞₀)

local notation "𝘟₁" => (fun z₉ => A.issues o G 𝕍 ha (r := r) (m := m) (w := w) (i := i) (t := t) (U := U) (μ := μ) (β := β) (η := η) (L' := L') (h' := h') (σ := σ) (P₇ := P₇) (z₀ := z₉))
local notation "𝘟₂" => (trioSet (𝘟₁ 𝘏₁) (𝘟₁ 𝘏₂) (𝘟₁ 𝘏₃))
local notation "𝘟₃" => (c ∉ 𝘟₂ T)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem reviewed [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (hv : 𝘞₃) (hp : (∀ c₇, Finset.card (P₇ c₇) ≤ u₈)) :
    (Rare ((σ₆).law (h.samples o).mass.positive) 𝘞₄) 𝘟₂ p₈ := by
  exact Rare.trio (A.face_tests o G 𝕍 ha h hf hc (.inl rfl) hv hp)
    (A.face_tests o G 𝕍 ha h hf hc (.inr (.inl rfl)) hv hp)
    (A.face_tests o G 𝕍 ha h hf hc (.inr (.inr rfl)) hv hp) hv.price.le

omit [NeZero w] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in
theorem issue_free [Fintype C] (hu : 𝘏₅) (hs : 𝘟₃) :
    c ∉ 𝘞₅ T := by
  obtain ⟨h₁,h₂,h₃⟩ := trio_out.mp hs
  rcases hu with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  exact h₃

end Atlas

end AH.Mosaic
