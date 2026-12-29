module

public import Pairing.MosaicFare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A rare set of cells with too many long arrivals at the physical scale -/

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
local notation "𝘎₇" => (Regime m w r A' ν 𝘎₆)
local notation "𝘎₈" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘎₆ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘐₃" => (Trio.angle A' q' W' m')
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')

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
local notation "𝘓₃" => (Trio.flank A' a')

variable {ℓ₄ : ℕ} {κ₄ : ℝ}
local notation "𝘓₆" => (fun c₉ => flagged 𝘑₉ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m) c₉) (fun j _ => ¬(𝘓₀ j ∧ True)))

open Thinning
local notation "𝘔₀" => (Coupled K₃ ν v m)
local notation "𝘔₁" => (physicalFactor K₃)
local notation "𝘔₂" => (bandPrice K₃)
local notation "𝘔₃" => (scanFactor I 𝘔₂ 𝘔₁)
local notation "𝘔₄" => (seedRate I m w 𝘔₁)
local notation "𝘔₅" => (𝘔₃*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)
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

omit [NeZero w] [Fintype X] [Fintype I] [AddCommGroup X] in
theorem smaller_fee (hp : 0 ≤ p) (hp' : p ≤ 1) :
    tighten p ≤ p ∧ tighten p ≤ 1 := by
  have he : tighten p ≤ p := by
    unfold tighten
    linarith only [hp,mul_le_of_le_one_right hp hp']
  exact ⟨he,he.trans hp'⟩

set_option maxHeartbeats 1600000 in
theorem excess [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘎₇) (hc : 𝘍₇) (h₁ : 𝘎₈) (hf : 𝘐₇) (hd : 𝘍₆)
    (hl : (w:ℝ) ≤ AH.side l) (hs : 1 ≤ σ) (hw : σ ≤ w)
    (hx : 𝘕₅) (hm : 𝘔₀) (he : w = w₉) (hi : 𝘕₀) (hb : 𝘔₇) (ht : 𝘕₂)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Rare ((σ₆).law h₁.mass.positive) d (flaggedSet 𝘕₇) p := by
  have hπ := A.ticket o G 𝕍 ha z hc h₁ hd hm he
  have h₀ : w*w ≤ 𝘓₃ := by
    rw [hx.1,hx.2]
    exact (Nat.le_add_right _ _).trans (Trio.flank_size hs).1
  have hh (c : C) : (𝑎₅ 0 c).card * (Real.exp 1*(𝘔₅ * fare I b₄)) ≤ (𝘔₉:ℝ)/2 := by
    have hg' := A.core_size o G h hg hd.dim c
    subst w
    exact fare_per_point hm hb hg'
  have hj := A.long_cost o G 𝕍 ha h hg z hc h₁ hf hd hl hs hw hx.1 h₀
    (rate_pos hm.unit hm.factor).le hπ ht (allowance_cap hm hi) hh
  have h₂ := smaller_fee hp hp'
  have h₃ := smaller_fee (sq_nonneg _) h₂.2
  have h₄ := smaller_fee (sq_nonneg _) h₃.2
  have h₅ := (suppression hm hi).trans (z.exits.trans
    (pow_le_pow_left₀ (sq_nonneg _) (h₄.1.trans (h₃.1.trans h₂.1)) (B₉+1)))
  exact hj.rare (by positivity) hp h₅

end Atlas

end AH.Mosaic
