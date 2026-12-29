module

public import Pairing.SeasonAboard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Support of the original two physical words with their actual moving times -/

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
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

variable [NeZero (cell K₃ ν)]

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

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘭₆" => (fun e₆ => Nonempty (Retain e₆ 𝘏₇ (fun j => e₆ j ∈ 𝘏₆) 𝘏₈ True ()) ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₂ 𝘦₄ T K L' h' t U β η ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₃ 𝘦₅ T K L' h' t U β η)
local notation "𝘭₇" => (scanDial e₉ 𝘦₂ T t β h')
local notation "𝘭₈" => (scanDial e₉ 𝘦₃ T t β h')

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₃" => (deepSite δ (𝑎₅ r c))
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

local notation "𝘳₀" => (m:ℝ)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}
local notation "𝘿₀" => (F₇.place 𝘏₁ j₇)
local notation "𝘿₁" => (F₇.place 𝘏₂ j₇)
local notation "𝘿₃" => (F₇.words j₇)
local notation "𝘿₄" => (𝘿₃ ∘ 𝘑₇)
local notation "𝘿₅" => (𝘿₃ ∘ 𝘑₈)
local notation "𝘿₆" => (F₇.pathway 𝘑₇ 𝘑₈ j₇)

local notation "𝙀₂" => ((runway I m σ)^2)
local notation "𝙀₃" => (𝘳₀^2*runway I m σ)
local notation "𝙀₄" => (solo (regime I m σ) 𝘒₁ 𝘱₅ 𝙀₂ 𝙀₃ σ H₈ D₈ 𝘿₄)
local notation "𝙀₅" => (solo (regime I m σ) 𝘒₂ 𝘱₆ 𝙀₂ 𝙀₃ σ H₈ D₈ 𝘿₅)
local notation "𝙀₉" => (inBox G (D₈*σ) (𝘿₁-𝘿₀))

local notation "𝙁₀" => (site δ 𝘒₁ 𝘿₀ 𝘿₄)
local notation "𝙁₁" => (site δ 𝘒₂ 𝘿₁ 𝘿₅)
local notation "𝙁₂" => (accepts 𝘦₄ δ 𝘱₅ 𝘯₆ 𝘭₇ m σ D₈ H₈ η 𝘿₀ 𝘿₄)
local notation "𝙁₃" => (accepts 𝘦₅ δ 𝘱₆ 𝘯₇ 𝘭₈ m σ D₈ H₈ η 𝘿₁ 𝘿₅)
local notation "𝙁₄" => (timing 𝘭₇ 𝘦₄ δ 𝘿₀ 𝘿₄ (Prod.fst (Sigma.snd 𝘿₆)))
local notation "𝙁₅" => (timing 𝘭₈ 𝘦₅ δ 𝘿₁ 𝘿₅ (Prod.snd (Sigma.snd 𝘿₆)))
local notation "𝙁₆" => (𝘿₀ ∈ 𝑎₅ 1 c)
local notation "𝙁₇" => (Subtype.val j₇ ∈ E₉)
local notation "𝙁₈" => (0 ≤ D₈*σ)
local notation "𝙁₉" => (𝙁₂ ∧ 𝙁₃ ∧ 𝙁₄ ≠ 0 ∧ 𝙁₅ ≠ 0)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 5200000 in
include h₉ in
theorem crossing (hc : 𝘍₇) (ht : 𝘐₈) (he : c ∈ C₇) (hx : 𝙁₆) (hm : 𝙁₇)
    (hh : 𝘱₃) (hr : 𝘱₄) (hη : 12*η ≤ 1) (hw : 𝘭₆ e₉)
    (hd : 𝙁₈) (hp : 𝙀₄) (hq : 𝙀₅) :
    𝙁₉ := by
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  have hW := A.in_home (r := r) (m := m) (c := c) o G h₉.mesh
  have hy : 𝑎₅ r c ⊆ 𝘏₉ := area_mono (Nat.le_add_right ..)
  have hv : ∀ x, 𝘯₃ x → 𝘯₄ x := fun _ h => ⟨c,he,h⟩
  have ha' := (A.safe o G 𝕍 ht).2.still
  have hb := hc.bounds
  obtain ⟨h₁,h₂⟩ := Run.positive_halves A G 𝕍 ha h₉
  have hn := Run.physical_ticks (F := F) A G h₉
  have hs : 𝙀₉ := by
    rw [← F₇.total g₂,add_sub_cancel_left]
    exact solo.last G hp
  have h₀ := Passage.still G hd 𝘿₀
  have h₃ (k) : 𝘯₃ (𝙁₀ k) := A.depth o G h₉.mesh hx
    (solo_region G hp (fun _ => hn _) h₁ h₀ (le_refl 𝘱₀) k).1 hh hr
  have h₄ (k) : 𝘯₃ (𝙁₁ k) := A.depth o G h₉.mesh hx
    (solo_region G hq (fun _ => hn _) h₂ hs (le_refl 𝘱₀) k).1 hh hr
  obtain ⟨h₅,h₆⟩ := A.corridors (E₉ := E₉) o G 𝕍 ha F₇ h₉ hc he hx hh hr hη hw
  have h₇ := ha.decompose (Trio.flank_eq 𝕍.room)
  obtain ⟨r'⟩ := hw.1
  refine ⟨⟨hp,?_,h₅.clock _ h₀ _ hp⟩,⟨hq,?_,h₆.clock _ hs _ hq⟩,?_,?_⟩
  · exact F₇.allowed g₂ hW subset_union_left (fun _ => id) hy le_rfl g₃.order hv hm h₃
      (fun _ => F₇.guarded (Trio.divide_first h₇) ha')
  · exact F₇.allowed g₃ hW subset_union_right (fun _ => id) hy g₂.order le_rfl hv hm h₄
      (fun _ => F₇.guarded (Trio.divide_second h₇) ha')
  · exact F₇.time_positive g₂ r' hb.ht hb.hβ hb.hgap hw.2.1.loss hc.accuracy hc.small
  exact F₇.time_positive g₃ r' hb.ht hb.hβ hb.hgap hw.2.2.loss hc.accuracy hc.small

end Atlas

end AH.Mosaic
