module

public import Pairing.MosaicNearby
public import Pairing.SeasonOriginal
public import Pairing.RideAgreement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Agreement of the closed route with its global pair of words and pin values -/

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
local notation "a₀" => (w:ℝ)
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
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face
local notation "𝘕₉" => (A.vertex G o (4*w))

variable [NeZero (cell K₃ ν)]

local notation "𝘘₆" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₁)

local notation "𝘙₁" => (inbound G 𝘕₉ w 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m)) (𝑎₅ B₉) 𝘑₆ (b₄*σ))
local notation "𝘙₂" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃)
local notation "𝘙₃" => (admitted δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃ 𝜋₅ 𝘙₁)
local notation "𝘙₄" => (origins I 𝜋₅ d r 𝘏₁ 𝘙₂ 𝘙₃)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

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
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}
local notation "𝘨₃" => (γ₉ (r₉ j₉))
local notation "𝘨₄" => (α₉ j₉)

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {C₇ : Finset C} {V₇ : X → Prop}
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₃" => (Rules.table 𝘸₀ m σ D₈ H₈ η)

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

local notation "𝘾₂" => (Table.Recorder 𝘸₃ T 𝘦₂ 𝘦₃ t β)
local notation "𝘾₃" => (Route X I 𝘦₄ 𝘦₅)
local notation "𝘾₄" => (Fibre.line r₉ (fun _ => none))
local notation "𝘾₅" => (fun j f => Table.weight 𝘸₃ j (𝘾₄ j) f ≠ 0)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}
local notation "𝘿₀" => (F₇.place 𝘏₁ j₇)
local notation "𝘿₆" => (F₇.pathway 𝘑₇ 𝘑₈ j₇)
local notation "𝘿₇" => (g₉.atMid j₉)
local notation "𝘿₈" => (fun j => F₇.place 𝘏₁ j = 𝘨₄ ∧ F₇.place 𝘏₃ j = 𝘨₃ ∧ Subtype.val j = 𝘿₇ ∧ 𝘘₆ 𝘨₄ = F₇.words j)
local notation "𝘿₉" => (𝘿₈ j₇)

local notation "𝙂₁" => (𝘾₅ j₉ 𝘿₆)
local notation "𝙂₅" => (𝘨₄ ∈ 𝘙₄ T c)

open Pulse
variable {i₉ : κ₉} {f₉ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
local notation "𝙃₀" => (actualTrip δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃)
local notation "𝙃₁" => (𝙃₀ ∘ g₉.atMid)
local notation "𝙃₂" => (fun j => nearTrip 𝜋₅ d δ 𝘒₁ 𝘒₂ (α₉ j) (𝙃₁ j))
local notation "𝙃₅" => (Sigma.fst 𝘿₆ = 𝙃₁ j₉)
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)
local notation "𝙃₇" => (fun (g₈ : 𝘾₂) f => rider 𝙃₆ 𝘾₄ (Table.Recorder.parts g₈ 𝘾₄ f))
local notation "𝙃₈" => (fun j => Inked δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ (g₉.atMid j))

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2400000 in
include h₉ in
theorem exact_ride (hc : 𝘍₇) (hj : 𝘿₉) : 𝙃₅ := by
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  have hW := A.in_home (r := r) (m := m) (c := c) o G h₉.mesh
  have ho := F₇.actual (j₀ := j₇) hW g₂ g₃ (𝕍.clocks ha).2.1 hc.bounds.hsim
  exact ho.trans (congrArg 𝙃₀ hj.2.2.1)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2400000 in
include h₉ in
theorem actual_nearby (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hx : 𝙂₅) (hj : 𝘿₉) :
    𝙃₂ j₉ := by
  obtain ⟨_,_,_,_,hh,_⟩ :=
    A.named (p := 𝘎₆) o G 𝕍 ha h₉.mesh h₉.growth h₉.season.regime hc hf ht hx
  rw [hj.2.2.2] at hh
  have hn : 0 ≤ b₄*σ := mul_nonneg (zero_le_one.trans h₉.season.plan.travel)
    (by linarith only [h₉.season.large])
  have he := A.exact_ride o G 𝕍 ha g₉ F₇ h₉ hc hj
  have ho : nearTrip 𝜋₅ d δ 𝘒₁ 𝘒₂ 𝘿₀ (Sigma.fst 𝘿₆) :=
    A.nearby_of_short o G h₉.mesh hn h₉.season.close hh.1 hh.2
      (F₇.total (Run.serial A G 𝕍 ha h₉ hc).1)
  rw [he,hj.1] at ho
  exact ho

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 4400000 in
theorem actual_ink (hc : 𝘍₇) (ht : 𝘐₈) (hj : 𝘿₉) (hu : 𝙂₁) : (fun j u => ∀ (g₈ : 𝘾₂) (f : κ₉ → 𝘾₃), f j = u → 𝙃₈ j (𝙃₇ g₈ f j)) j₉ 𝘿₆ := by
  intro g₈ f he
  obtain ⟨g₂,g₃,e₁,e₂,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  have hW := A.in_home (r := r) (m := m) (c := c) o G h₉.mesh
  have ht₂ : T 𝘏₃ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have hr := g₈.records j₉ (𝘾₄ j₉) 𝘿₆ hu
  change Inked δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ 𝘿₇ _
  rw [← hj.2.2.1]
  apply F₇.registered («a₀» := Table.a 𝘸₃ j₉ (𝘾₄ j₉)) (a₀' := Table.a' 𝘸₃ j₉ (𝘾₄ j₉))
    (t := t) (β := β) hW g₂ g₃ e₁ e₂ hj.1.symm hj.2.1.symm _ ht₂
  simp only [Table.Recorder.parts,he]
  exact hr

end Atlas

end AH.Mosaic
