module

public import Pairing.MosaicAdmit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sight, scan costs and survey data for every admitted site -/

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
local notation "𝘌₇" => (F.Aligned A' K q' W' m' k')

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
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

local notation "𝘏₅" => (z₀ = 𝘏₁ ∨ z₀ = 𝘏₂ ∨ z₀ = 𝘏₃)
local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₂" => (slab m' k' (Fin.val 𝑓₉) ((Fin.val 𝑔₉)+2*V₆) 𝘏₉)
local notation "𝘐₃" => (Trio.angle A' q' W' m')
local notation "𝘐₄" => (Sight G 𝘏₉ 𝑓₉ 𝑔₉ z₀ 𝘐₃ 𝘐₂ k' 𝘌₅)
local notation "𝘐₅" => (Ready 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ t U μ β η K L' h' i G (j₁,some false) (j₂,some true) 𝑓₉ 𝑔₉ z₀ k' 300 𝘐₂ 𝘎₂ T)
local notation "𝘐₆" => (Survey 𝘏₇ δ 𝘏₈ 𝒮₉ 𝒟₉ t U μ β ν η K 𝘍₂ L' h' 𝘌₀ 𝘌₃ 8 𝑓₉ 𝑔₉ m' k' 300 𝘌₅ 256)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)
local notation "𝘐₉" => ((1+6*η)^K * Real.exp (walkError 𝑑₄ 0 𝘍₂ K (Finset.card 𝘎₂) 𝘌₀ η 8 (L'*𝑑₈) (dilate t U) 𝛺₈))

omit [NeZero w] in
theorem angle_sight (h : 𝑮₅) (ha : 𝘌₇) (hc : 𝘍₇) (hf : 𝘐₇) (hu : 𝘏₅) :
    𝘐₄ := by
  obtain ⟨hl,hr,_⟩ := view_bounds 𝕍 hu 0
  have he : widthBound 𝑑₄ w (r+pad m) + F.strips k' ≤ 𝘌₅ := by
    refine Nat.add_le_add ?_ ha.rows
    unfold widthBound
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  rw [← ha.same_angle hf]
  exact A.visible_span o G h hc he le_rfl le_rfl hl hr.le

theorem inspect [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘎₇) (hc : 𝘍₇) (ht : 𝘐₈) (hu : 𝘏₅) :
    𝘐₅ := by
  have he := (A.safe o G 𝕍 ht).1
  exact A.monitored o G h hc he (A.area_budget o G h hg c) z.space
    (by omega) le_rfl le_rfl hc.order (𝕍.contains _) (view_bounds 𝕍 hu V₆).2.2

theorem survey_price [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (h₁ : 𝘎₈) (ha : 𝘌₇) (hc : 𝘍₇) :
    𝘐₆ ∧ 𝘐₉ ≤ Real.exp 1 := by
  have g := hc.bounds
  have hw := A.area_budget (m := m) (r := r) o G h hg
  exact ⟨hc.survey i (home_width (hw c)),h₁.prices.scan g.ht g.hu g.hgap
    (A.rim_bound (d₀ := ℱ₉) (r₀ := ℛ₉) (k' := k') o G hw ha.rows c)⟩

end Atlas

end AH.Mosaic
