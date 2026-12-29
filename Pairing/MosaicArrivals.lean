module

public import Pairing.MosaicReturns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All but at most the pool allowance return on short trajectories -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘑₉" => (Heat.Windows.afterView 𝘑₆)
local notation "𝘒₀" => (Trio.Slot (a'*q'))
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘓₀" => (fun j : Word (𝘒₀ ⊕ 𝘒₀) I => shortTrip 𝘒₁ (b₄*σ) (j ∘ Sum.inl) ∧ shortTrip 𝘒₂ (b₄*σ) (j ∘ Sum.inr))
local notation "𝘓₁" => flagged 𝘑₉ 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ 𝘏₉ (fun j _ => ¬(𝘓₀ j ∧ True))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}
local notation "𝘓₆" => (fun c₉ => flagged 𝘑₉ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m) c₉) (fun j _ => ¬(𝘓₀ j ∧ True)))

open Thinning
local notation "𝘔₈" => (pool I K₃ ν)
local notation "𝘔₉" => (⌈𝘔₈⌉₊)
local notation "𝘕₇" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ 𝘔₉ ≤ Finset.card (Finset.filter (fun x₇ => x₇ ∈ 𝑎₅ r c₉ ∧ 𝘓₆ c₉ x₇ T₇) (𝑎₅ 0 c₉)))

open Census.Face
def combineSets {B : Type} (s t : Finset B) := s ∪ t

local notation "𝘕₈" => (fun T₇ => combineSets (𝘏₄ T₇) (flaggedSet 𝘕₇ T₇))
local notation "𝘕₉" => (A.vertex G o (4*w))
local notation "𝘖₀" => (stock G T 𝘏₃ w (𝘕₉ c))
local notation "𝘖₁" => (fun y₉ => shortTrip 𝘒₁ (b₄*σ) (y₉ ∘ 𝘑₇) ∧ shortTrip 𝘒₂ (b₄*σ) (y₉ ∘ 𝘑₈))
local notation "𝘖₂" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₃)
local notation "𝘖₃" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ 𝘏₉)
local notation "𝘖₄" => (c ∉ 𝘕₈ T)
local notation "𝘖₅" => (fun y₉ => 𝘖₃ y₉ T ∧ 𝘖₁ (𝘖₂ y₉))
local notation "𝘖₆" => (Finset.filter 𝘖₅ 𝘖₀)
local notation "𝘖₇" => (Finset.filter (fun x₇ => x₇ ∈ 𝑎₅ r c ∧ 𝘓₁ x₇ T) (𝑎₅ 0 c))

set_option maxHeartbeats 1200000 in
theorem available [Fintype C] (h : 𝑮₅) (ht : 𝘖₄) :
    ((𝘖₀ \ 𝘖₆).card:ℝ) ≤ 𝘔₈ := by
  simp only [combineSets,mem_union,not_or,mem_flagged] at ht
  obtain ⟨he,hq⟩ := ht
  have hi : (𝘖₇).card < 𝘔₉ :=
    lt_of_not_ge fun hn => hq ⟨he,hn⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (Nat.lt_ceil.mp hi).le
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨_,hh,ho⟩ := mem_filter.mp hx
  have hm : 𝜋₅ x = c := A.inner G o h hh
  have hy : x ∈ 𝑎₅ 0 c := in_area.mpr (by rw [hm,A.measure.self])
  have hu : x ∈ 𝑎₅ r c := area_mono (Nat.zero_le _) hy
  have hz := A.remains o G 𝕍 he (z₀ := 𝘏₃) (.inr (.inr rfl)) hu ho
  refine mem_filter.mpr ⟨hy,hu,hz,?_⟩
  intro hs
  exact hn (mem_filter.mpr ⟨hx,hz,hs.1⟩)

end Atlas

end AH.Mosaic
