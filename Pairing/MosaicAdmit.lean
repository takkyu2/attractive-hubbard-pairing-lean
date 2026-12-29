module

public import Pairing.MosaicThree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Observations admitted by the three simultaneous escape tests -/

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
local notation "𝘐₀" => (Equipped 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ F.reserved 𝘎₄ T K L' h' t U β η)
local notation "𝘐₁" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ z₀ 𝘏₉)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

omit [Fintype X] [Fintype I] [AddCommGroup X] [NeZero w] in
theorem view_bounds (hu : 𝘏₅) (s : ℕ) :
    𝑓₉ < z₀ ∧ z₀ < 𝑔₉ ∧ z₀ ∈ 𝕍.rows s := by
  rcases hu with rfl|rfl|rfl
  · exact ⟨𝕍.start.lower,𝕍.start.upper,mem_union_right _ (by simp)⟩
  · exact ⟨𝕍.middle.lower,𝕍.middle.upper,mem_union_right _ (by simp)⟩
  exact ⟨𝕍.finish.lower,𝕍.finish.upper,mem_union_right _ (by simp)⟩

omit [NeZero w] in
theorem safe [Fintype C] (ht : 𝘐₈) :
    ¬obstruction 𝘎₉ T c ∧ 𝘐₀ := by
  have he : ¬obstruction 𝘎₉ T c := fun hb => (triple_clear.mp ht).1 (.inl hb)
  exact ⟨he,A.equipped o G he⟩

omit [NeZero w] in
theorem tethered [Fintype C] (ht : 𝘐₈) :
    ¬roaming 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ (𝑎₅ r c) 𝘏₉ T :=
  fun he => (triple_clear.mp ht).1 (.inr (.inl he))

omit [NeZero w] in
theorem remains [Fintype C] (ht : 𝘐₈) (hu : 𝘏₅)
    (hx : x ∈ 𝑎₅ r c) (ho : onSpan (finePins I T) (pinSlot X I z₀) x) :
    𝘐₁ x T := by
  obtain ⟨h₁,h₂,h₃⟩ := triple_clear.mp ht
  by_contra hc
  rcases hu with rfl|rfl|rfl
  · exact h₁ (.inr (.inr ⟨x,hx,ho,hc⟩))
  · exact h₂ (.inr (.inr ⟨x,hx,ho,hc⟩))
  exact h₃ (.inr (.inr ⟨x,hx,ho,hc⟩))

end Atlas

end AH.Mosaic
