module

public import Pairing.SeasonGauged
public import Pairing.SeasonVotes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Transfer both simultaneous bounds while retaining the lifted winding on each class -/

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
local notation "τ₆" => (β*scale t U)

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₂" => (Trio.periods A' q')

variable {v K₃ : ℝ}

variable {N : ℕ}

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘏₂" => 𝕍.middle.row

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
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
local notation "𝘥₅" => (pinSlot X I)
local notation "𝘥₉" => (𝘥₅ 𝘏₂)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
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

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}
local notation "𝘼₃" => (σ^𝑑₄)

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

open Pulse
variable {i₉ : κ₉}

local notation "𝙆₀" => (2*Rules.moves I m σ)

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

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝚌₀" => (fun b => ¬Photo.adjacent δ (p₉ (!b)) (p₉ b))

variable {G₁ : Finset X}

local notation "𝘳₇" => (A.vertex G o (4*w))

variable {c₁₀ c₁₁ : C}

variable {P₈ : Socket κ₉ Ω₉ (Strip X I (AH.side n'))}
variable {f₃ f₅ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
variable {r₃ : κ₉ ≃ Ω₉}

variable {T₃ : Record X (AH.side n')}

variable {r₅ : ℕ}
local notation "𝚖₀" => (Real.exp (ν*((∑ b, 𝘱₅ b)+(∑ b, 𝘱₆ b))))
local notation "𝚖₁" => (𝚖₀*(8:ℝ)^𝑑₄)
local notation "𝚖₂" => (𝚖₀*(tubeMass I D₈)^2/4)

local notation "𝚗₀" => (Recording (j₁ := j₁) (j₂ := j₂) (q' := q') (F := F) (δ := δ) (t := t) (U := U) (μ := μ) (β := β) (ν := ν) (η := η) (A' := A') (W' := W') (K := K) (L' := L') (h' := h') (m' := m') (k' := k') (w := w) (r := r) (m := m) (σ := σ) (D₈ := D₈) (K₃ := K₃) (v := v) (u₈ := u₈) (p₈ := p₈) (C₈ := C₈) (H₈ := H₈) (b₄ := b₄) (w₈ := w₈) (r₈ := r₈) (r₅ := r₅) (r₉ := r₉) (r₇ := r₇) (l := l) (k₉ := k₉) (ε₉ := ε₉) (Z₈ := Z₈) (d := d) (src₉ := src₉) (dst₉ := dst₉) (d₇ := d₇) (N₈ := N₈) (k₈ := k₈) (H := H) (N₇ := N₇) (u₇ := u₇) (q₅ := q₅) (n' := n') (q₆ := q₆) (D₉ := D₉))

variable [Fintype Λ₇] {lot₇ : Λ₇ → Beacon.Bond m' X → Fin J₅}
variable {ρ₈ : C → C → ℕ}
local notation "𝚘₅" => (tighten (tighten ξ))
local notation "𝚘₆" => (tighten (𝚘₅/2))
local notation "𝚘₇" => (Fibre.Deck.Layout.tolerance 3 k₈ N₇ 𝚘₅)
local notation "𝚘₈" => (Fibre.Deck.Layout.budget (Veil.rate 3 N₇) (tighten ξ))
local notation "𝚘₉" => (Beacon.samples δ t U μ β i (AH.side n'))
local notation "𝚙₀" => (Cubic.Mass.law 𝚘₉ (Beacon.ScaledMass.positive (Trio.Sampled.mass (Run.samples h₉ o))))
local notation "𝚙₄" => (fun D => Edition.Secured D src₉ dst₉ p₉ 𝘥₉ 𝘮₀ 𝘮₁ ρ₈ k₈ N₇ N₈ 𝘼₃ 𝚖₁ 𝚖₂ H ξ)
local notation "𝚙₆" => (k₈ ≤ 𝙈₂)
local notation "𝚙₇" => (𝚘₅/2 ≤ 1/8)

local notation "𝚙₈" => (fun _ : C => univ.image p₉)
local notation "𝚙₉" => ((Beacon.Bond m' X → Fin J₅) × (X → Bool))
local notation "𝚚₀" => (q = tighten (tighten (tighten 𝚘₆)))
local notation "𝚚₃" => (Rare (Veil.Gate.choose 𝚙₀ J₅ (Beacon.Bond m' X)) 𝘮₁ 𝙉₅ 𝚘₆)
local notation "𝚚₄" => (p₈ = q)
local notation "𝚚₅" => (u₇ = 𝚘₇)
local notation "𝚚₆" => (q₅ = 𝚘₈)

variable {base : C → ℤ} {jump : E₉' → ℤ} {θ : ℝ} {A₇ : ℕ}
local notation "𝛀₀" => (fun x : X => ((ZMod.val (Cell.coord G o x i)):ℤ))
local notation "𝛀₁" => (Assigned.Chart src₉ dst₉ 𝜋₅ (AH.side l) 𝛀₀ base jump)
local notation "𝛀₂" => (16*(D₈*σ) ≤ (AH.side l:ℝ))
local notation "𝛀₃" => (𝙉₀ (𝘪₇ true) (𝘪₇ false) ≤ 2)
local notation "𝛀₄" => (Beacon.Control l 𝘪₉ 𝙆₀ A₇ t U 𝘌₀ θ)
local notation "𝛀₅" => (Finset.card 𝘩₁ ≤ A₇)
local notation "𝛀₆" => (Beacon.clockBad (n := n') (X := X) l k' 𝘩₁)
local notation "𝛀₉" => (𝘮₀ true = 𝘮₀ false)

local notation "𝛄₀" => (𝚙₀ (fun T₇ => bit (𝛀₆ T₇)) ≤ 1/4)

set_option maxHeartbeats 8200000 in
theorem key_ballot (h : 𝚗₀) (hs : (∀ b, 𝚌₀ b)) (hu : 2 ≤ u₈)
    (hv : 𝚚₄) (hU : 𝚚₅) (hQ : 𝚚₆) (hk : 𝚙₆)
    (hx : 0 < ξ) (hy : ξ ≤ 1) (hn : 𝚚₀) (h₁ : (∀ c c', ρ₈ c c' ≤ watchMetric I d c c')) (h₂ : (∀ c c', ρ₈ c c' ≤ 𝘮₁ c c'))
    (hM : (∀ T₇ : Record X (AH.side n'), 0 ≤ Records.mass U β T₇)) (hr : 𝚚₃)
    (ha₇ : 𝛀₁) (hl₇ : 𝛀₂) (hp₇ : 𝛀₃) (hs₇ : 𝛀₄) (hd₇ : 𝛀₅) (hc₇ : 𝛀₉) (hb₇ : 𝛄₀) : (∃ (J Ω : Type) (_ : Fintype J) (_ : Fintype Ω) (D : Edition C J Ω δ n' t U μ β i), 𝚙₄ D ∧ ∃ S : Album.Lifts (Stencil.album (Edition.stencil D)) src₉ dst₉ (AH.side l) jump, Album.Lifts.error S (Edition.turns D (AH.side l)) (2*(θ/(AH.side l:ℝ)))) := by
  subst p₈
  have h₃ : 0 < 𝚘₆ := by unfold tighten; positivity
  have h₄ : 𝚙₇ := by
    have h₀ := (smaller_fee hx.le hy).2
    have ht : 0 ≤ tighten ξ := sq_nonneg _
    change (tighten ξ/2)^2/2 ≤ 1/8
    linarith only [mul_le_mul h₀ h₀ ht zero_le_one]
  have h₅ : 𝚘₆ ≤ 1 := by
    have h₀ : 0 ≤ 𝚘₅ := sq_nonneg _
    exact (smaller_fee (div_nonneg h₀ zero_le_two) (h₄.trans (by norm_num))).2
  have hf := frequency_ok (zero_lt_one.trans_le h₉.season.plan.names) h₉.season.supply
  have hP (c : C) : (𝚙₈ c).card ≤ u₈ :=
    card_image_le.trans (by simpa using hu)
  have he := Run.seams (ξ₇ := Thinning.both X (Beacon.Bond m' X) J₅ hf)
    (b₉ := 𝘳₇) (P₇ := 𝚙₈) (α₇ := Prod.snd) A o G 𝕍 ha h₉
    h.focus h.timing h.outlook hP h₃ h₅ hn (Thinning.trials hf)
  refine A.key_gauged (Λ₇ := 𝚙₉) (α₇ := Prod.snd) (lot₇ := Prod.fst)
    (ξ₇ := Thinning.both X (Beacon.Bond m' X) J₅ hf) (b₉ := 𝘳₇) (P₇ := 𝚙₈)
    o G 𝕍 ha h₉ h (fun c b => mem_image_of_mem p₉ (mem_univ b)) rfl hs hU hQ hk h₄ hM
    (Thinning.thresholds hf) ?_ ?_ ha₇ hl₇ hp₇ hs₇ hd₇ hc₇ hb₇
  · exact he.restrict (f := id) injective_id h₁ (fun _ _ h => h)
  exact hr.restrict (f := id) injective_id h₂ (fun _ _ h => h)

end Atlas

end AH.Mosaic
