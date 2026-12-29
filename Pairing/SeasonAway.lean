module

public import Pairing.SeasonApart
public import Pairing.SeasonRest
public import Pairing.SeasonSeated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # End faces and prescribed pins see only well separated background particles -/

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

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

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₉" => (Fleet.rest (Subtype.val : ↥𝘧₅ → X) E₉)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))
local notation "𝘰₃" => (F₇.place 𝘏₁ ∘ 𝘯₉)
local notation "𝘰₄" => (F₇.place 𝘏₂ ∘ 𝘯₉)
local notation "𝘰₅" => ((fun j => F₇.words j ∘ 𝘑₇) ∘ 𝘯₉)
local notation "𝘰₆" => ((fun j => F₇.words j ∘ 𝘑₈) ∘ 𝘯₉)

variable {H₈ : ℝ} {r₈ : ℕ}

local notation "𝘲₀" => (Embedding.trans 𝘯₉ (Embedding.subtype (fun x => x ∈ 𝘧₅)))
local notation "𝘲₁" => (F₇.place 𝘏₃ ∘ 𝘯₉)
local notation "𝘲₂" => (arrival 𝘰₃ 𝘰₅ δ)
local notation "𝘲₃" => (arrival 𝘰₄ 𝘰₆ δ)

local notation "𝘴₀" => (𝘜₆ ≤ 4*w)
local notation "𝘴₁" => (fun x₉ => ∃ k₉, k₉+1 ≤ r ∧ x₉ ∈ 𝑎₅ k₉ c)
local notation "𝘴₃" => (itinerary δ 𝒮₉ 𝒟₉ T L')
local notation "𝘴₅" => (𝘴₃ 𝘏₂ 𝘏₁)
local notation "𝘴₆" => (𝘴₃ 𝘏₂ 𝘏₃)

local notation "𝘵₄" => (fun j => 𝘴₅ (𝘲₀ j) (𝘰₃ j))
local notation "𝘵₅" => (fun j => 𝘴₆ (𝘲₀ j) (𝘲₁ j))
local notation "𝘵₈" => (fun j => 𝘲₀ j ∉ E₉)
local notation "𝘵₉" => (fun x₉ => x₉ ∈ P₇ c)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

include ha in
theorem rest_calls [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (ht : 𝘐₈) :
    (∀ j, 𝘵₄ j) ∧ (∀ j, 𝘵₅ j) ∧ (∀ j, 𝘵₈ j) := by
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h hc
  obtain ⟨m₁,_,m₃⟩ := 𝕍.clocks ha
  have hW := A.in_home (c := c) (m := m) (r := r) o G h.mesh
  have ht₁ : T 𝘏₁ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have ht₂ : T 𝘏₃ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  exact ⟨fun _ => (F₇.call m₁ ht₁ g₂.lo (g₂.order.trans g₂.hi) hW).1,
    fun _ => (F₇.call m₃ ht₂ (g₃.lo.trans_le g₃.order) g₃.hi hW).1,fun j => j.property⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2300000 in
theorem rest_away [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (ht : 𝘐₈)
    (hs : 𝘟₃) (hg : 𝘴₀) :
    (∀ x y, 𝘴₁ x → y ∈ E₉ → 𝘴₅ y x → away G 𝘰₃ 𝘜₆ x) ∧
    (∀ x y, 𝘴₁ x → y ∈ E₉ → 𝘴₆ y x → away G 𝘲₃ 𝘜₆ x) ∧
    (∀ x, 𝘴₁ x → 𝘵₉ x → away G 𝘲₂ 𝘜₆ x ∧ away G 𝘰₄ 𝘜₆ x) ∧
    (∀ j, 𝘲₂ j ∈ 𝘧₅) ∧ (∀ j, 𝘰₄ j ∈ 𝘧₅) := by
  obtain ⟨h₁,h₂,h₃⟩ := A.rest_calls (E₉ := E₉) o G 𝕍 ha F₇ h hc ht
  obtain ⟨h₄,h₅,_,h₆,_⟩ := A.rest_positions (E₉ := E₉) o G 𝕍 ha F₇ h hc
  rw [h₄,h₅,h₆]
  refine ⟨?_,?_,?_,fun j => (𝘯₉ j).property,fun j => (𝘯₉ j).property⟩
  · intro x y hx hy he j
    refine Nat.cast_lt.mpr (A.apart o G 𝕍 ha h (.inl rfl) ht hs hg hx (h₁ j).back.started
      (.inl ⟨he.back.started,fun hj => h₃ j ?_⟩))
    rw [((h₁ j).origin (hj.symm ▸ he))]
    exact hy
  · intro x y hx hy he j
    refine Nat.cast_lt.mpr (A.apart o G 𝕍 ha h (.inr (.inr rfl)) ht hs hg hx (h₂ j).back.started
      (.inl ⟨he.back.started,fun hj => h₃ j ?_⟩))
    rw [((h₂ j).origin (hj.symm ▸ he))]
    exact hy
  intro x hx hp
  refine (fun hp₀ => And.intro hp₀ hp₀) ?_
  intro j
  exact Nat.cast_lt.mpr (A.apart o G 𝕍 ha h (.inr (.inl rfl)) ht hs hg hx
    (h₁ j).started (.inr hp))

end Atlas

end AH.Mosaic
