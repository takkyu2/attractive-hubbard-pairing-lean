module

public import Pairing.MosaicBalances
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exceptional set for all screens, displacement losses and face populations -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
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
local notation "w₉" => (4*(4*cell K₃ ν):ℕ)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
local notation "𝘍₆" => (Trio.Conditions δ t U μ β ν η 256 q' W' 300 𝘌₅ m')
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₅" => (p₀*2*(2*V₆+1)+3)
local notation "𝘎₆" => (tighten (tighten p))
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
local notation "𝘐₃" => (Trio.angle A' q' W' m')
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

local notation "𝘑₀" => (F.bins (𝕍.start.post,some false))
local notation "𝘑₂" => (F.bins (𝕍.finish.post,some false))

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
local notation "𝘒₆" => (Heat.bias (w:ℝ))
local notation "𝘓₀" => (fun j : Word (𝘒₀ ⊕ 𝘒₀) I => shortTrip 𝘒₁ (b₄*σ) (j ∘ Sum.inl) ∧ shortTrip 𝘒₂ (b₄*σ) (j ∘ Sum.inr))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}
local notation "𝘓₆" => (fun c₉ => flagged 𝘑₉ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m) c₉) (fun j _ => ¬(𝘓₀ j ∧ True)))

open Thinning
local notation "𝘔₀" => (Coupled K₃ ν v m)
local notation "𝘔₁" => (physicalFactor K₃)
local notation "𝘔₂" => (bandPrice K₃)
local notation "𝘔₃" => (scanFactor I 𝘔₂ 𝘔₁)
local notation "𝘔₄" => (seedRate I m w 𝘔₁)
local notation "𝘔₇" => (512*Real.exp 1*𝘔₃*fare I b₄ ≤ 1/2)
local notation "𝘔₈" => (pool I K₃ ν)
local notation "𝘔₉" => (⌈𝘔₈⌉₊)
local notation "𝘕₀" => (𝑑₄ = 2 ∨ 𝑑₄ = 3)
local notation "𝘕₁" => (occupancyCap I K₃ ν)
local notation "𝘕₂" => (fundedLists G t U μ β i w 𝘒₆ 𝘔₄ 𝘐₃ 𝘕₁ N₆)
local notation "𝘕₃" => (Trio.blockUnits w σ)
local notation "𝘕₄" => (Trio.spanUnits σ)
local notation "𝘕₅" => (a' = 𝘕₄ ∧ A' = 𝘕₃)
local notation "𝘕₇" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ 𝘔₉ ≤ Finset.card (Finset.filter (fun x₇ => x₇ ∈ 𝑎₅ r c₉ ∧ 𝘓₆ c₉ x₇ T₇) (𝑎₅ 0 c₉)))

open Census.Face
local notation "𝘕₈" => (fun T₇ => combineSets (𝘏₄ T₇) (flaggedSet 𝘕₇ T₇))
local notation "𝘕₉" => (A.vertex G o (4*w))
local notation "𝘖₀" => (stock G T 𝘏₃ w (A.vertex G o (4*w₉) c))
local notation "𝘖₁" => (fun y₉ => shortTrip 𝘒₁ (b₄*σ) (y₉ ∘ 𝘑₇) ∧ shortTrip 𝘒₂ (b₄*σ) (y₉ ∘ 𝘑₈))
local notation "𝘖₂" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₃)
local notation "𝘖₃" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ 𝘏₉)
local notation "𝘖₄" => (c ∉ 𝘕₈ T)
local notation "𝘖₅" => (fun y₉ => 𝘖₃ y₉ T ∧ 𝘖₁ (𝘖₂ y₉))
local notation "𝘖₆" => (Finset.filter 𝘖₅ 𝘖₀)

variable [NeZero (cell K₃ ν)]
local notation "𝘖₈" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₀ 𝘏₁ true
local notation "𝘖₉" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₂ 𝘏₃ false
local notation "𝘗₀" => (fun T₇ => combineSets (𝘖₈ T₇) (𝘖₉ T₇))
local notation "𝘗₁" => (fun T₇ => combineSets (𝘗₀ T₇) (𝘕₈ T₇))
local notation "𝘗₂" => (c ∉ 𝘗₁ T)
local notation "𝘗₃" => (baseDensity I K₃ ν)
local notation "𝘗₄" => (readDelay (𝑑₄:ℝ) (𝘗₃/10^20))
local notation "𝘗₅" => (readings G w₉ t U μ β 𝘗₃ i N₆)
local notation "𝘗₇" => (cell K₃ ν:ℝ)
local notation "𝘗₉" => ((4/3)/(q':ℝ) ≤ 𝘗₄)
local notation "𝘘₀" => (tighten 𝘎₆)
local notation "𝘘₁" => (tighten 𝘘₀)
local notation "𝘘₂" => (Regime m w r A' ν 𝘘₁)
local notation "𝘘₃" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘘₁ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)
local notation "𝘘₄" => (16*reserve 1 (r+1) ≤ 𝘎₆^(r+1+1)*𝘗₇)

set_option maxHeartbeats 1400000 in
theorem quota [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘘₂) (hc : 𝘍₇) (h₁ : 𝘘₃) (hf : 𝘐₇) (hd : 𝘍₆)
    (hl : (w:ℝ) ≤ AH.side l) (hs : 1 ≤ σ) (hw : σ ≤ w)
    (hx : 𝘕₅) (hm : 𝘔₀) (he : w = w₉) (hi : 𝘕₀) (hb : 𝘔₇) (ht : 𝘕₂)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : N₆ = l'+l') (hr : 𝘗₅) (hq : 𝘗₉) (hz : 𝘘₄) :
    Rare ((σ₆).law h₁.mass.positive) d 𝘗₁ p := by
  have hp₂ := (smaller_fee (sq_nonneg _) (smaller_fee hp hp').2).2
  have hj := A.excess (p := 𝘎₆) o G 𝕍 ha h hg z hc h₁ hf hd hl hs hw hx hm he hi
    hb ht (sq_nonneg _) hp₂
  have hh := A.triple (p := 𝘎₆) o G 𝕍 h hg (sq_nonneg _) z h₁ hn ha hc
  exact (A.balances o G 𝕍 ha h hg hm he hi h₁.mass hn hr hd hq hz).union
    (hh.union hj (sq_nonneg _)) hp

set_option maxHeartbeats 900000 in
theorem locally [Fintype C] (h : 𝑮₅) (he : w = w₉) (hc : 𝘍₇) (ht : 𝘗₂) :
    𝘐₈ ∧ normal G 𝜋₅ d (r+1) K₃ ν 𝘏₁ true T c ∧
      normal G 𝜋₅ d (r+1) K₃ ν 𝘏₃ false T c ∧ 𝘔₈ ≤ ((𝘖₆).card:ℝ) := by
  have hu : 𝘖₄ := fun hn => ht (mem_union_right _ hn)
  have h₀ := A.available o G 𝕍 ha h hu
  simp only [combineSets,mem_union,not_or] at ht
  obtain ⟨h₁,_,h₂⟩ := A.sounds o G 𝕍 hc ht.2.1
  have heq := card_sdiff_add_card_eq_card (filter_subset 𝘖₅ 𝘖₀)
  have hh := congrArg (Nat.cast (R := ℝ)) heq
  rw [Nat.cast_add] at hh
  subst w
  have hw' := A.read G o h A.measure (fun _ _ => le_rfl) h₂ ht.1.2
  refine ⟨ht.2.1,A.read G o h A.measure (fun _ _ => le_rfl) h₁ ht.1.1,hw',?_⟩
  have hi := A.inner G o h (center_covered G w₉ (A.vertex G o (4*w₉) c))
  have hl := hw'.low (z := A.vertex G o (4*w₉) c) (by rw [hi,A.measure.self]; omega)
  linarith only [hh,h₀,hl]

end Atlas

end AH.Mosaic
