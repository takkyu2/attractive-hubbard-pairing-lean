module

public import Pairing.SeasonFace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Motion and separation of each local occupied site on a tested face -/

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

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

variable {N : ℕ}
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
local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₁" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ z₀ 𝘏₉)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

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
local notation "𝘞₅" => (tripleSet 𝘝₃ 𝘝₄ 𝘞₀)
local notation "𝘞₈" => (onSpan (finePins I T) (pinSlot X I z₀))
local notation "𝘞₉" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ z₀)
local notation "𝘟₀" => (fun g₇ => 𝘝₆ (g₇ ∘ 𝘑₇) ∧ 𝘝₇ (g₇ ∘ 𝘑₈))

omit [NeZero w] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem stable_at [Fintype C] (hu : 𝘏₅) (ht : 𝘐₈) (hv : c ∉ 𝘞₅ T)
    (hx : x ∈ 𝑎₅ r c) (ho : 𝘞₈ x) :
    𝘐₁ x T ∧ 𝘟₀ (𝘞₉ x) ∧
    (∀ z ∈ P₇ c, 𝘜₆ < mileage G (x-z)) ∧
    (∀ y ∈ 𝑎₅ r c, 𝘞₈ y → y ≠ x → 𝘜₆ < mileage G (y-x)) := by
  have hh := A.remains o G 𝕍 ht hu hx ho
  obtain ⟨h₁,h₂,h₃⟩ := triple_clear.mp hv
  refine ⟨hh,Classical.byContradiction fun hf => h₃ ⟨ht,x,hx,hx,hh,hf⟩,?_,?_⟩
  · exact fun z hz => lt_of_not_ge fun hs => h₂ ⟨ht,z,hz,x,hx,hs,hh⟩
  exact fun y hy hy₁ he => lt_of_not_ge fun hs =>
    h₁ ⟨ht,x,hx,hx,hh,y,hy,he,hs,A.remains o G 𝕍 ht hu hy hy₁⟩

end Atlas

end AH.Mosaic
