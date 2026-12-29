module

public import Pairing.SeasonOffset
public import Pairing.RideFoundation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual covered nodes and available ports from the three physical observations -/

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
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

variable {C₈ : ℝ}

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

local notation "𝘤₄" => (slideTime 𝒮₉ (2*L'))
local notation "𝘤₅" => (fun y₇ => Bin.later (F.bins y₇) (2*L'))
local notation "𝘤₆" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝘤₄ 𝘤₅ ∅ 𝘎₄ 𝘎₀
local notation "𝘤₇" => (fun T₇ => univ.filter (obstruction 𝘤₆ T₇))
local notation "𝘤₉" => (c ∉ 𝘤₇ T)

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}
local notation "𝘥₂" => (Audited δ 𝘏₆ 𝒮₉ 𝒟₉ T K L' h' t U β η)
local notation "𝘥₃" => (guardStock δ 𝒮₉ 𝒟₉ T L' t U μ β)
local notation "𝘥₄" => (Pulse.covered 𝘥₃)
local notation "𝘥₅" => (pinSlot X I)
local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)

omit [NeZero (cell K₃ ν)] [NeZero w] [Fintype I] in
theorem deep_home (h : 𝑮₅) (hx : x ∈ 𝘏₉) : deepSite δ 𝘏₆ x := by
  have hn {x₇ y₇ : X} (he : nextTo δ x₇ y₇) : d (𝜋₅ y₇) c ≤ 1 + d (𝜋₅ x₇) c := by
    refine (A.measure.tri _ (𝜋₅ x₇) _).trans (Nat.add_le_add_right ?_ _)
    rw [A.measure.symm (𝜋₅ y₇) (𝜋₅ x₇)]
    exact A.step G o h _ _ he
  have hm := in_area.mp hx
  intro y₇ hy
  have hl : d (𝜋₅ y₇) c ≤ 1 + (r+pad m) := by
    rcases hy with rfl|he
    · omega
    exact (hn he).trans (Nat.add_le_add_left hm _)
  refine ⟨in_area.mpr (by omega),fun _ he => in_area.mpr ?_⟩
  exact (hn he).trans (by omega)

omit [NeZero (cell K₃ ν)] [NeZero w] in
theorem audited [Fintype C] (hc : 𝘍₇) (ht : 𝘐₈) : 𝘥₂ := by
  have hu := (A.safe o G 𝕍 ht).2.seen
  have hh := hc.bounds
  have hy : 1 ≤ dilate t U := le_trans (by norm_num) hh.hy
  exact ⟨⟨hh.hsim,hc.ribbon.fill.1,hu.clean.read⟩,hu,hh.hgap,hh.ht,hh.hu,hh.hβ,hc.accuracy,
    hc.small,(div_le_one (pow_pos (zero_lt_one.trans_le hy) 99)).mpr
      ((le_trans (by norm_num) hh.hy).trans (le_self_pow₀ hy (by decide)))⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

include ha in
theorem covered_at [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hx : x ∈ 𝘏₉) (hl : 𝘥₇ < τ₇) (hr : τ₇ ≤ 𝘥₈) : (τ₇,x) ∈ 𝘥₄ := by
  have hv : 𝘏₂ = 𝘏₁ ∨ 𝘏₂ = 𝘏₂ ∨ 𝘏₂ = 𝘏₃ := .inr (.inl rfl)
  have hu := A.angle_sight (c := c) o G 𝕍 h.mesh ha hc hf hv
  have he := A.inspect (p := 𝘎₆) o G 𝕍 h.mesh h.growth h.season.regime hc ht hv
  have hb := (he.buffered.inside _ (hu.inner τ₇ x hl hr hx)).2
  have hm := A.deep_home o G h.mesh hx
  apply (A.audited o G 𝕍 hc ht).covers _ hm (A.all_marks o G 𝕍 hc ht hs (hm _ (.inl rfl)).1)
  rw [carried_iff]
  exact (carried_iff ..).mp hb

end Atlas

end AH.Mosaic
