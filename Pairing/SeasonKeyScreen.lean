module

public import Pairing.SeasonKeyPass
public import Pairing.ScreenAnchor
public import Pairing.DriveControl

/-! # Finite inverse estimates, calibrated prices and leftover capacity on a recovered reference -/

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

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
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
local notation "𝘌₂" => (Trio.periods A' q')
local notation "𝘌₃" => (Trio.bottom q' W')

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row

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
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₀" => (stripTimes m' k' (Fin.val 𝘏₁) (Fin.val 𝘏₃))
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₄" => (𝘩₃+(2*r₇+1))
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))
local notation "𝘪₉" => (𝘌₂*3)

variable {J₇ J₈ : Type}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₈" => (3*𝘍₂)

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

open Pulse
variable {i₉ : κ₉}
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)

local notation "𝙆₀" => (2*Rules.moves I m σ)
local notation "𝙆₁" => (2*r₈)
local notation "𝙆₂" => (3*budget 𝑑₄ w (B₉+𝙆₁))
local notation "𝙆₃" => (𝙆₂*𝙆₀+𝙆₂*𝙆₀)
local notation "𝙆₄" => (K+𝙆₃)
local notation "𝙆₅" => ((2:ℝ)^𝙆₃*𝘌₀)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}
local notation "𝙈₂" => (2*(𝘪₄+1))
local notation "𝙈₄" => (𝙈₂+8)

local notation "𝙉₀" => (Beacon.length (m := m') G)
local notation "𝙉₁" => (Veil.route 𝙉₀ 𝘪₇)
local notation "𝙉₂" => (Beacon.readLevel (n := n') δ t U μ β 𝘫₂ 𝘫₁ i k' 𝙉₁)
local notation "𝙉₃" => (Finset.product 𝘩₁ (univ : Finset X))
local notation "𝙉₄" => (fun z : Beacon.Label m' X => 𝜋₅ (Prod.snd z))
local notation "𝙉₅" => (Veil.Lens.impact 𝘮₁ 𝙉₀ 𝙉₄ 𝙉₃ (𝙈₄+1) D₉ q₆ 𝙉₂)
local notation "𝙉₇" => (univ.biUnion (fun j => labels 𝘩₁ 𝜋₅ 𝘮₁ (𝜋₅ (α₉ j)) (𝘪₄+1)))

local notation "𝙊₃" => (fun c c' => d c c'+1 < D₉)
local notation "𝙊₅" => (1/𝘫₂ ≤ q₆^(1+4:ℕ))
local notation "𝙊₆" => (r₇ = 𝙆₁)

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "a₀" => (w:ℝ)
local notation "𝙈₁" => (𝘮₈*𝘪₉+𝘮₈*𝙆₀+𝘮₈)
local notation "𝙈₃" => (Pricing.threshold q₅ 𝙈₂ k₈)
local notation "𝙈₅" => (Pricing.Calibrated 𝑑₄ 𝙈₁ 𝘮₈ 𝘍₂ 𝙆₀ 𝙆₄ 𝙈₂ k₈ 𝘌₀ 𝙆₅ η 𝘌₃ q₅ 𝘫₁)
local notation "𝙈₆" => (Pricing.fee 𝑑₄ 𝙈₁ 𝘮₈ 𝘍₂ 𝙆₀ 𝙆₄ 𝘌₀ 𝙆₅ η 𝘫₁ (dt (AH.side n')*(β*U/2)))
local notation "𝙈₇" => (𝙈₆ ≤ 𝙈₃)
local notation "𝙈₈" => (Socket.Margin q₅ 𝘫₂ 𝘫₁ 𝙈₃ 𝙈₂ k₈)
local notation "𝙈₉" => (spacetime δ t U μ β i T)
local notation "𝙉₆" => (𝙉₅ (T,lot))
local notation "𝙊₇" => (Matrix.det 𝙈₉ ≠ 0)

local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}
local notation "𝚆₉" => (keyZone 𝜋₅ d r₉ G₀)

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₃" => (keyFlux I 𝘏₁ 𝘏₃ 𝚈₁)
local notation "𝚈₄" => (fixedStock δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₅" => (fixedMoves δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₆" => (traceBits I T₄)
local notation "𝚈₇" => (Road δ (blankRecord T) 𝘦₄ 𝚈₆ 𝚈₅ 𝚆₉)
local notation "𝚈₈" => (Road δ (blankRecord T) 𝘦₅ 𝚈₆ 𝚈₅ 𝚆₉)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝚋₁" => (A.keyRules (T := T) (T₄ := T₄) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (G₀ := G₀) (w₈ := w₈) (r₈ := r₈) (r₉ := r₉) o G 𝕍 ha h₉ e₈ e₇)
local notation "𝚋₃" => (Rules.table 𝚋₁ m σ D₈ H₈ η)
local notation "𝚋₆" => (CheckedFields 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ t U β η 𝙆₅)
local notation "𝚋₇" => (ChecksOn 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝚈₇ 𝚈₈ 𝚈₄ 𝚈₅)
local notation "𝚋₈" => (fun P => 𝚋₇ P 𝚈₆ t U μ β η)
local notation "𝚋₉" => (Table.Recorder 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ t β)

local notation "𝚍₂" => (Yard 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝚈₄ 𝚈₅ t U μ β η 𝜋₅ 𝘮₁ r₇ 𝘩₃ 𝘪₉ 𝘮₈ 𝘪₇ 𝘩₀ 𝘩₁ 𝒮₉ k' 𝘫₂ 𝘌₀)

variable {G₁ : Finset X}

local notation "𝚎₇" => (fun j x => 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ x))

variable {P₈ : Socket κ₉ Ω₉ (Strip X I (AH.side n'))}
variable {f₃ f₅ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
variable {r₃ : κ₉ ≃ Ω₉}
local notation "𝚏₂" => (Table.weight 𝚋₃)
local notation "𝚏₃" => (Table.tolls 𝚋₃)
local notation "𝚏₄" => (fun r f => Roll.Background.inside (Tolls.graph 𝚏₃) 𝚏₂ (Fibre.line r (AH.Label.shut κ₉)) f univ)
local notation "𝚏₅" => (fun (g₈ : 𝚋₉) r f => Table.Recorder.frame g₈ 𝙃₆ 𝚈₆ (Fibre.line r (AH.Label.shut κ₉)) f univ)
local notation "𝚏₆" => (measureAt δ t U μ β i k' 𝙉₁ 𝘫₂ lot p₉ 𝘥₉ none T)
local notation "𝚏₇" => (fun (g₈ : 𝚋₉) => Table.Recorder.inspection g₈ 𝙃₆ 𝚈₆ U μ i k' 𝙉₁ 𝘫₂ lot 𝙉₃ 𝜋₅ 𝘮₁ 𝘷₁ ans)
local notation "𝚏₈" => (fun (g₈ : 𝚋₉) r f => Table.Recorder.scene g₈ 𝘦₆ 𝘥₉ 𝘦₇ 𝚈₆ 𝘷₁ (𝚏₇ g₈) r f)
local notation "𝚏₉" => (fun (g₈ : 𝚋₉) => 𝚏₈ g₈ r₃ f₃)
local notation "𝚐₅" => (fun g => Scene.Screened (𝚏₉ g) δ t U μ β i p₉ 𝘥₉ T 𝘮₁ 𝙈₂ 𝘫₂ 𝘫₁ 𝙈₃ 𝙉₆)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 6400000 in
theorem key_screen (hs : 𝚋₈ P₈) (hy : 𝚍₂) (ha' : 𝚋₆)
    (hrg : ∀ s ∈ 𝚈₄, (fun s => ∃ j, 𝚎₇ j (Span.site s) ≤ 𝘪₄) s) (g₈ : 𝚋₉) (ha₀ : ans = 𝚏₆) (hf : 𝚏₄ r₃ f₃)
    (hg : T = 𝚏₅ g₈ r₃ f₃) (hm : 𝙊₇)
    (hs' : 𝙈₅) (he : 𝙈₇) (hp : ∀ z ∈ 𝙉₇, ∀ y, ans (z,y)) (hq : 0 ≤ q₆)
    (hu : q₆ ≤ 1) (hb : 𝙊₅) (hr : 𝙊₆) (hd : ∀ c c', 𝙊₃ c c') : 𝙈₈ ∧ 𝚐₅ g₈ := by
  subst r₇
  refine g₈.screen_reference (grid₀ := G) (i₀ := i) (board := 𝘷₁) (lot := lot) (ans := ans)
    (f₁ := f₃) (r' := r₃) (r₇ := 1) (r₆ := 2*((3*𝙆₁+4096+(2*𝙆₁+1))+1)+8)
    hs hy ha' hrg h₉.gap hf hg.symm hm (fun _ => rfl) le_rfl hs' he
    (closed_answers G 𝕍 ha₀) board_subset hp le_rfl hq hu hb ?_ ?_
  · exact fun _ _ h => (Veil.direct 𝘮₀ d _ _).trans h
  exact fun _ _ _ => lt_of_le_of_lt (Nat.add_le_add_right (Veil.direct 𝘮₀ d _ _) _) (hd _ _)

end Atlas

end AH.Mosaic
