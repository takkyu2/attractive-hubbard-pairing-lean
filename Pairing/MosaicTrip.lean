module

public import Pairing.MosaicSound
public import Pairing.HitchView
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging an excessive displacement to the actual arrival point in an accepted cell -/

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
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'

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
local notation "𝑑₈" => (dt N₆*τ₆)
local notation "𝛺₈" => (dt N₆*(β*U/2))

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
local notation "𝘍₆" => (Trio.Conditions δ t U μ β ν η 256 q' W' 300 𝘌₅ m')
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))
local notation "𝘎₂" => (rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ c))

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₂" => (slab m' k' (Fin.val 𝑓₉) ((Fin.val 𝑔₉)+2*V₆) 𝘏₉)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₉" => ((1+6*η)^K * Real.exp (walkError 𝑑₄ 0 𝘍₂ K (Finset.card 𝘎₂) 𝘌₀ η 8 (L'*𝑑₈) (dilate t U) 𝛺₈))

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
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)
local notation "𝘒₄" => (∑ j, 𝘒₃ (𝘑₇ j))
local notation "𝘒₅" => (∑ j, 𝘒₃ (𝘑₈ j))
local notation "𝘒₆" => (Heat.bias (w:ℝ))
local notation "𝘒₇" => (Heat.price I 𝘒₄ 𝘒₆ * Heat.price I 𝘒₅ 𝘒₆)
local notation "𝘒₈" => (Census.duration 𝒮₉ τ₆)
local notation "𝘒₉" => (perSeed I 𝘌₀ η 8 (dilate t U) ν 𝘒₈ (w:ℝ) ρ₄)
local notation "𝘓₀" => (fun j : Word (𝘒₀ ⊕ 𝘒₀) I => shortTrip 𝘒₁ (b₄*σ) (j ∘ Sum.inl) ∧ shortTrip 𝘒₂ (b₄*σ) (j ∘ Sum.inr))
local notation "𝘓₁" => flagged 𝘑₉ 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ 𝘏₉ (fun j _ => ¬(𝘓₀ j ∧ True))
local notation "𝘓₂" => Witness δ t U μ β 𝘌₀ i G 𝘍₂ K L' 300 k' 𝘌₅ 𝒮₉ 𝘐₂ 𝘎₂ 𝘏₆ (𝑎₅ r c) 𝑓₉ 𝑔₉
local notation "𝘓₃" => (Trio.flank A' a')

set_option maxHeartbeats 1400000 in
theorem overrun [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘎₇) (hc : 𝘍₇) (h₁ : 𝘎₈) (hf : 𝘐₇) (hd : 𝘍₆)
    (hl : (w:ℝ) ≤ AH.side l) (hs : 1 ≤ σ) (hw : σ ≤ w)
    (hx : a' = Trio.spanUnits σ) (hh : w*w ≤ 𝘓₃)
    (hr : 0 ≤ ρ₄) (hπ : 𝘒₉ * 𝘒₇ ≤ π₄)
    (he : ∀ T ∈ E₄, c ∉ 𝘏₄ T) :
    𝘓₂ 𝘏₃ E₄ (𝘓₁) 𝘒₆ ρ₄ 𝘐₉ (π₄ * fare I b₄) := by
  let _ : Nonempty ↥𝘏₆ := (A.area_live G o h A.measure B₉ c).to_subtype
  have hv : 𝘏₃ = 𝘏₁ ∨ 𝘏₃ = 𝘏₂ ∨ 𝘏₃ = 𝘏₃ := .inr (.inr rfl)
  have hs' := A.angle_sight (c := c) o G 𝕍 h ha hc hf hv
  have h₀ := (A.survey_price (c := c) o G h hg h₁ ha hc).1
  have hm := (𝕍.clocks ha).2.2
  obtain ⟨_,hf₁,_,hf₂,he₁,he₂⟩ := 𝕍.duration_at ha hd.slow hd.fast hh hs hx
  refine h₀.travel 𝘑₆ hs' hm (fun j _ => j.property)
    (fun T hT => A.inspect o G 𝕍 h hg z hc (he T hT) hv)
    (hs.trans hw) hl hc.ticks he₁ he₂ (area_mono (by omega)) hr hπ hs hw hf₁ hf₂
    (d := 𝘒₁) (d' := 𝘒₂) (b := b₄)

end Atlas

end AH.Mosaic
