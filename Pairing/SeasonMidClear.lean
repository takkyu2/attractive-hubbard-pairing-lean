module

public import Pairing.SeasonCrossing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No selected midpoint can coincide with a tested probe -/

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

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)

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
local notation "𝘖₁" => (fun y₉ => shortTrip 𝘒₁ (b₄*σ) (y₉ ∘ 𝘑₇) ∧ shortTrip 𝘒₂ (b₄*σ) (y₉ ∘ 𝘑₈))

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}
local notation "𝘜₆" => (gapRadius I m σ)

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

local notation "𝘟₁" => (fun z₉ => A.issues o G 𝕍 ha (r := r) (m := m) (w := w) (i := i) (t := t) (U := U) (μ := μ) (β := β) (η := η) (L' := L') (h' := h') (σ := σ) (P₇ := P₇) (z₀ := z₉))
local notation "𝘟₂" => (trioSet (𝘟₁ 𝘏₁) (𝘟₁ 𝘏₂) (𝘟₁ 𝘏₃))
local notation "𝘟₃" => (c ∉ 𝘟₂ T)

variable {C₈ : ℝ}

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}
local notation "𝘥₅" => (pinSlot X I)
local notation "𝘥₉" => (𝘥₅ 𝘏₂)

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}
local notation "𝘨₃" => (γ₉ (r₉ j₉))
local notation "𝘨₄" => (α₉ j₉)

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

local notation "𝘴₇" => (onSpan (finePins I T) 𝘥₉)

local notation "𝘶₆" => (fun b => p₉ b ∈ P₇ c)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)
local notation "𝘷₂" => (scanDial (e₈ j₉) 𝘦₂ T t β h')
local notation "𝘷₃" => (scanDial (e₈ j₉) 𝘦₃ T t β h')

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₃" => (Rules.table 𝘸₀ m σ D₈ H₈ η)

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

local notation "𝘾₄" => (Fibre.line r₉ (fun _ => none))
local notation "𝘾₅" => (fun j f => Table.weight 𝘸₃ j (𝘾₄ j) f ≠ 0)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}
local notation "𝘿₀" => (F₇.place 𝘏₁ j₇)
local notation "𝘿₁" => (F₇.place 𝘏₂ j₇)
local notation "𝘿₂" => (F₇.place 𝘏₃ j₇)
local notation "𝘿₃" => (F₇.words j₇)
local notation "𝘿₄" => (𝘿₃ ∘ 𝘑₇)
local notation "𝘿₅" => (𝘿₃ ∘ 𝘑₈)
local notation "𝘿₆" => (F₇.pathway 𝘑₇ 𝘑₈ j₇)

local notation "𝙀₆" => (fun b => 𝘜₆ < mileage G (𝘿₁ - p₉ b))

local notation "𝙁₆" => (𝘿₀ ∈ 𝑎₅ 1 c)

local notation "𝙂₀" => (Table.Cells.permit 𝘷₁ j₉ (𝘾₄ j₉))
local notation "𝙂₁" => (𝘾₅ j₉ 𝘿₆)
local notation "𝙂₃" => (Passage.valid δ (fun _ _ _ => True) (fun _ _ _ => True) 𝘨₄ 𝘨₃ p₉ none (Sigma.fst 𝘿₆))
local notation "𝙂₄" => (Passage.timed (scanDial (e₈ j₉) 𝘦₂ T t β h') (scanDial (e₈ j₉) 𝘦₃ T t β h') 𝘦₄ 𝘦₅ δ 𝘨₄ 𝘿₆)
local notation "𝙂₇" => (𝘿₀ = 𝘨₄)
local notation "𝙂₈" => (𝘿₂ = 𝘨₃)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2400000 in
include h₉ in
theorem mid_clear (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘟₃) (hx : 𝙁₆) (hr : 2 ≤ r)
    (hu : 𝘖₁ 𝘿₃) (hp : ∀ b, 𝘶₆ b) : ∀ b, 𝙀₆ b := by
  obtain ⟨g₂,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  have h₀ : 𝘿₁ = j₇.val := F₇.home (𝕍.clocks ha).2.1
  have ho : 𝘴₇ 𝘿₁ := h₀.symm ▸ (seated_iff.mp j₇.property).2.1
  have hd : inBox G (b₄*σ) (𝘿₁-𝘿₀) := by
    rw [← F₇.total g₂,add_sub_cancel_left]
    exact hu.1.last G
  have he : d (𝜋₅ 𝘿₀) (𝜋₅ 𝘿₁) ≤ 1 := A.coarse G o h₉.mesh hd (by
    rw [Nat.one_mul]
    have h₁ : 0 ≤ b₄*σ := mul_nonneg (zero_le_one.trans h₉.season.plan.travel)
      (by linarith only [h₉.season.large])
    linarith only [h₁,h₉.season.close])
  have hm : 𝘿₁ ∈ 𝑎₅ r c := in_area.mpr ((A.measure.tri _ _ _).trans
    ((Nat.add_le_add ((A.measure.symm ..).trans_le he) (in_area.mp hx)).trans hr))
  have hv := A.issue_free o G 𝕍 ha (.inr (.inl rfl)) hs
  exact fun b => (A.stable_at o G 𝕍 ha (.inr (.inl rfl)) ht hv hm ho).2.2.1 _ (hp b)

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 3200000 in
theorem local_admits (hc : 𝘍₇) (he : 𝙂₀) (hx : 𝙂₇) (hy : 𝙂₈)
    (hp : ∀ b, 𝙀₆ b)
    (hu : accepts 𝘦₄ δ 𝘱₅ 𝘯₆ 𝘷₂ m σ D₈ H₈ η 𝘿₀ 𝘿₄)
    (hv : accepts 𝘦₅ δ 𝘱₆ 𝘯₇ 𝘷₃ m σ D₈ H₈ η 𝘿₁ 𝘿₅)
    (hz : 𝙂₄ ≠ 0) : 𝙂₁ := by
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  have ho : 𝙂₃ := by
    rw [← hx,← hy]
    exact F₇.original g₂ g₃
  rw [hx] at hu
  refine Rules.admits 𝘸₀ (i := j₉) (l := 𝘾₄ j₉) (v := 𝘿₆) hc.accuracy ?_ ho ?_
  swap
  · change Passage.timed 𝘷₂ (scanDial (e₈ (r₉.symm (r₉ j₉))) 𝘦₃ T t β h') 𝘦₄ 𝘦₅ δ 𝘨₄ 𝘿₆ ≠ 0
    rwa [Equiv.symm_apply_apply]
  refine ⟨he,hu,?_,fun _ => hp⟩
  change accepts 𝘦₅ δ 𝘱₆ 𝘯₇ (scanDial (e₈ (r₉.symm (r₉ j₉))) 𝘦₃ T t β h') m σ D₈ H₈ η 𝘿₁ 𝘿₅
  rwa [Equiv.symm_apply_apply]

end Atlas

end AH.Mosaic
