module

public import Pairing.SeasonFoundation
public import Pairing.SeasonSurvey
public import Pairing.SiteLens
public import Pairing.SelectCalm

/-! # All short words in a calibrated region are surveyed using an independent successful scan -/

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

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins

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
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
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

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

open Pulse
variable {i₉ : κ₉}

local notation "𝙆₀" => (2*Rules.moves I m σ)
local notation "𝙆₁" => (2*r₈)
local notation "𝙆₂" => (3*budget 𝑑₄ w (B₉+𝙆₁))
local notation "𝙆₃" => (𝙆₂*𝙆₀+𝙆₂*𝙆₀)
local notation "𝙆₄" => (K+𝙆₃)
local notation "𝙆₅" => ((2:ℝ)^𝙆₃*𝘌₀)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())

local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}

local notation "𝚈₆" => (traceBits I T₄)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘭₂" => (fun j => e₉ j ∈ 𝘏₆)
local notation "𝘭₃" => (Retain e₉ 𝘏₇ 𝘭₂ 𝘏₈ True ())
local notation "𝘱₁" => (x ∈ 𝑎₅ 1 c)
local notation "𝘱₂" => (inBox G 𝘱₀)
local notation "𝙆₆" => (𝜋₅ ∘ α₉)
local notation "𝙆₈" => (Census.Group.width 𝘭₂ 𝘍₂)
local notation "𝙆₉" => (Field.Present e₉ 𝘭₂ True)
local notation "𝙇₀" => (F.bins ∘ ϕ₉)
local notation "𝙇₃" => (Prepared e₉ δ 𝘭₂ True S₀ 𝙇₀ T K L' h' t U β η)
local notation "𝙆₇" => (univ.filter fun j => 𝘮₁ c (𝙆₆ j) ≤ B₉+𝙆₁)

local notation "𝚊₀" => (𝘒₃ ∘ ϕ₉)
local notation "𝚊₁" => (0 < ∑ b, 𝚊₀ b)
local notation "𝚊₂" => (SiteLens G 𝙇₀ 𝚊₀ S₀ (blankRecord T) 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₆ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ h' t U β ν η 𝙆₅ m σ D₈ H₈)
local notation "𝚊₅" => (Calmer I T T₄ 𝙇₀)

omit [NeZero (cell K₃ ν)] in
include h₉ in
set_option maxHeartbeats 1800000 in
theorem origin_count (hi : Injective α₉) : (𝙆₇).card ≤ 𝙆₂ := by
  have hz := A.area_le G o h₉.mesh (h₉.growth.shortcut 𝘮₀) (B₉+𝙆₁) c
  rw [← card_image_of_injective _ hi]
  refine le_trans (card_le_card ?_) (hz.trans ?_)
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact in_area.mpr (((A.measure.route 𝘮₀).symm ..).trans_le (mem_filter.mp hj).2)
  unfold budget
  simp only [Nat.mul_one,one_mul,Nat.mul_assoc]
  omega

omit [NeZero (cell K₃ ν)] in
include h₉ in
set_option maxHeartbeats 3600000 in
theorem local_lens (hc : 𝘍₇) (hb : Ribbon S₀ 𝙇₀ L') (hw : Nonempty 𝘭₃) (hp : 𝙇₃)
    (hx : 𝘱₁) (hh : 𝘱₃) (hr : 𝘱₄) (hi : Injective α₉) (ht : 𝚊₁) (hm : 𝚊₅) :
    𝚊₂ x e₉ := by
  have he : 𝙆₈ := fun _ => card_le_univ _ |>.trans_eq (Fintype.card_fin _)
  have hf (y) (hy : 𝘱₂ (y-x)) := A.home_face o G hw (A.depth o G h₉.mesh hx hy hh hr)
  have hF (y) (hy : 𝘱₂ (y-x)) : 𝙆₉ y := by
    obtain ⟨i,hi,hj⟩ := hf _ hy
    exact ⟨i,hj,hi⟩
  refine ⟨Prop,𝘭₂,True,hp.blank hb.fill.1,hf,?_⟩
  intro y w hy hs
  have hu := Run.physical_ticks (F := F) A G h₉
  have hz (k) := solo_region G hs (fun _ => hu _) ht hy (le_refl 𝘱₀) k
  apply Surveyed.calmer _ (fun _ _ => Iff.rfl) hm
  refine ⟨Prop,𝘭₂,True,c,h',B₉,K,𝙆₂,𝘌₃,hc.setting hb he 𝙆₃,hp,?_,?_,?_,?_⟩
  · exact fun k => ⟨hF _ (hz k).1,fun a => hF _ ((hz k).2 a)⟩
  · intro k hk
    have ha' : e₉ k ∈ 𝘏₆ := of_eq_true hk
    exact (Veil.direct 𝘮₀ d _ _).trans ((A.measure.symm ..).trans_le (in_area.mp ha'))
  · exact A.origin_count o G h₉ hi
  · exact le_of_eq (Nat.add_assoc ..)

end Atlas

end AH.Mosaic
