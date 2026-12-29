module

public import Pairing.MosaicFlight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint escape and obstruction law without a per-cell flight-cover hypothesis -/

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
local notation "σ₆" => samples δ t U μ β i N₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒯₉" => (F.Timing δ t U μ β ν η H D₀ R₀ b' j₁ j₂ K L' h' a m' k' Z₁)
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝒲₉" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B x))
local notation "𝒳₉" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved V 𝒲₉
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection
local notation "𝒲₈" => (Trio.candidates j₁ j₂)
local notation "𝑑₈" => (dt N₆*τ₆)
local notation "𝛺₈" => (dt N₆*(β*U/2))
local notation "𝑢₈" => (widthBound 𝑑₄ w (r+pad m+1)+F.strips k' ≤ Z₁)
local notation "𝒥₈" => (F.strips k' ≤ j)
local notation "ℌ₈" => (rimMax 𝑑₄ M j)
local notation "𝜅₈" => (fun s => ((1+6*η)^K * Real.exp (ν*H + walkError 𝑑₄ 1 M K s H η R₀ (L'*𝑑₈) (dilate t U) 𝛺₈)))

variable {b₀ K₀ : ℕ}
local notation "𝒥₉" => (Parcel.Simultaneous δ (𝑎₅ B) t U μ β η H D₀ q i G K A₀ ℌ₈ m' N₆ (Trio.Slot p₀))
local notation "𝑒₉" => (Real.exp (-(m:ℝ)))
local notation "𝜌₉" => (tighten p)
local notation "𝛥₉" => (4*𝑒₉ ≤ 𝜌₉^(B+1))

def escape (I : Type) [Fintype I] (Y₁ Y₂ Y₃ : C → Finset X) (D : Trio n' p₀) (j k : Fin p₀)
    (u : Fin (AH.side n')) (L : ℕ) (T : Record X (AH.side n')) (x : C) :=
  roaming (Parcel.home (Y₃ x)) I (fun _ => ()) () D.full.indices D.bins L
    (D.cut j false) (D.cut k true) (Y₁ x) (Y₂ x) T ∨
  ∃ v ∈ Y₁ x, onSpan (finePins I T) (pinSlot X I u) v ∧
    ¬confined (Parcel.home (Y₃ x)) I (fun _ => ()) () D.full.indices D.bins L
      (D.cut j false) (D.cut k true) u (Y₂ x) v T

local notation "𝒬₈" => escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B) F j₁ j₂ z₀ L'

private theorem filter_sub {U : Type} [Fintype U] {f g : U → Prop} [DecidablePred f]
    [DecidablePred g] (he : ∀ u, f u → g u) : univ.filter f ⊆ univ.filter g :=
  fun _ hu => mem_filter.mpr ⟨mem_univ _,he _ (mem_filter.mp hu).2⟩

private theorem filtered {U : Type} [Fintype U] {f : U → Prop} [DecidablePred f]
    {u : U} (hu : f u) : u ∈ univ.filter f :=
  mem_filter.mpr ⟨mem_univ _,hu⟩

set_option maxHeartbeats 750000 in
theorem exit_rare [Fintype C] (h : 𝑮₅) (z : 𝒯₉) (h₀ : Buffer m w) (hH : H ≤ 8*(w:ℝ)^2)
    (hm : ∀ c, (𝑎₅ B c).card ≤ M) (ha : a+2 ≤ 4*w) (hb : r+pad m+1+1 ≤ B)
    (hl : 𝑓₉ ≤ z₀) (hr : z₀ ≤ 𝑔₉)
    (hv : F.rows V₆ ⊆ V) (hw : 𝑢₈) (hj : 𝒥₈)
    (hc : ∀ s ≤ ℌ₈, 𝜅₈ s ≤ Real.exp m)
    (h₁ : ScaledMass δ t U μ β i N₆) (hd : stageBudget δ t U μ β i N₆)
    (hg : Growth d b₀) (hB : B ≤ K₀+pad m) (hs : bulk b₀ (K₀+1)*(m:ℝ)^2 ≤ Real.exp m)
    (h₂ : 𝒥₉) (hn : N₆ = l'+l') (hV : V.card ≤ A₀)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : 8*q ≤ 𝜌₉^(B+10)) (he : 𝛥₉) :
    Rare ((σ₆).law h₁.positive) d (fun T => univ.filter fun x => obstruction 𝒳₉ T x ∨ 𝒬₈ T x) p := by
  have ht : 0 ≤ 𝜌₉ := sq_nonneg _
  have ho := A.obstruction_rare o G h h₂ h₁ hq z.bounds.hgap hn z.band z.room hV
    z.bounds.he z.bounds.hk hm hj le_rfl ht hq'
  let Q := fun T x => ¬obstruction 𝒳₉ T x ∧ 𝒬₈ T x
  have hh := A.losses o (G := G) h A.measure (fun _ _ => le_rfl) hg h₀ hB hs z.length hH z.bounds
    h₁ F.partition hd (M := M) (K' := K) (W := 𝒲₈) (Q := Q)
    (fun c => flight_down (A.exit_cover (c := c) (i := i) o G h z h₀ hH hm ha hb hv hw hj hc)
      (@filter_sub _ _ (fun T => Q T c) _ (fun _ => Classical.propDecidable _) _ (fun _ ht => by
        refine ⟨ht.1,?_⟩
        rcases ht.2 with hx|⟨x,hx,ho,hx'⟩
        · exact hx
        exact roaming_of_seed hx hl hr ho hx')))
  have hf := hh.rare (by positivity) ht (by linarith only [he])
  apply (ho.union hf hp).down
  intro T x hx
  by_cases hbad : obstruction 𝒳₉ T x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hbad⟩)
  exact mem_union_right _ (@filtered _ _ (Q T) (fun _ => Classical.propDecidable _) x ⟨hbad,(mem_filter.mp hx).2.resolve_left hbad⟩)

end Atlas

end AH.Mosaic
