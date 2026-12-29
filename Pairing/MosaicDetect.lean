module

public import Pairing.MosaicMany
public import Pairing.PickScan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging joint local failures of any of the three types -/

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
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆

open Collection Wick.Clock GibbsTrace
variable {s₁ s₂ z₀ : Fin (AH.side n')} {b' θ ρ₄ π₄ κ₄ : ℝ} {Z₁ ℓ₄ : ℕ}
    {f : C → X → Record X (AH.side n') → Prop}
    {Q : Record X (AH.side n') → C → Prop}
    {U₀ : C → Finset X}
    {S₁ S₂ : C → Finset (Label m' X)}
    {s : C → ℝ}
local notation "𝕭₁" => (Bounds δ t U μ β ν H b' S₀ L' h' a m' k' Z₁)
local notation "𝕭₂" => (fundedLists G t U μ β i w (Heat.bias (w:ℝ)) ρ₄ θ κ₄ N₆)
local notation "𝕭₃" => (ScaledMass δ t U μ β i N₆)
local notation "𝕭₄" => (Witness δ t U μ β H i G M K L' a k' Z₁ S₀)
local notation "𝕭₅" => (Record X N₆)

set_option maxHeartbeats 800000 in
theorem detection [Fintype C] {y₇ : ℝ} (kind : CheckKind) (h : 𝑮₅) (hr : r ≤ B)
    (hb : 𝕭₁) (hf : 𝕭₂) (hm : 𝕭₃)
    (hh : s₂.val = s₁.val + 2*short θ N₆) (ht : s₂.val+2*Fintype.card X ≤ N₆)
    (hl : 2 ≤ κ₄) (hu : 0 ≤ y₇)
    (hp : ∀ c, kind.cost 𝑑₄ (U₀ c).card (Real.exp 1) π₄ ≤ y₇)
    (hs : ∀ c, s c ≤ Real.exp 1) (hρ : 0 ≤ ρ₄)
    (h₁ : ∀ c, ∀ E₄ : Finset 𝕭₅, (∀ T ∈ E₄, Q T c) →
      𝕭₄ (S₁ c) (S₂ c) (𝑎₅ B c) (𝑎₅ r c) s₁ s₂ z₀ E₄ (f c)
        (Heat.bias (w:ℝ)) ρ₄ (s c) π₄)
    (h₂ : ∀ T c, Q T c →
      kind.detected G (U₀ c) (𝑎₅ r c) (f c) T) :
    UniformTest ((σ₆).law hm.positive) d B Q (2*3*y₇) := by
  refine batch hm (by norm_num) (by positivity) ?_
  intro S hS hD
  let _ : Nonempty ↥S := hS.to_subtype
  let E₄ := univ.filter fun T => ∀ c ∈ S, Q T c
  have he T (hT : T ∈ E₄) (c : ↥S) : Q T c.val := (mem_filter.mp hT).2 _ c.property
  have hz := smaller_disk hr hD
  have h₃ c := h₁ (Subtype.val (c : ↥S)) E₄ (fun T hT => he T hT c)
  have hj := hb.detect (A.regions_apart G o h A.measure (fun _ _ => le_rfl) hD)
    (regions_disjoint A.measure hD) (regions_disjoint A.measure hz)
    (A.separated_points o G h hz) hh ht hf h₃ hρ
    (fun c => U₀ c.val) kind hl (Subset.refl E₄) (fun T hT c =>
      h₂ T _ (he T hT c))
  refine hj.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Z_pos ..).le)
  rw [← Fintype.card_coe S,← card_univ (α := ↥S),← prod_const]
  have hh (c : ↥S) := kind.charged 𝑑₄ (U₀ c.val).card (h₃ c).1 (h₃ c).2.1 (hs c.val)
  exact prod_le_prod₀ (fun c _ => (hh c).1) (fun c _ => (hh c).2.trans (hp c.val))

end Atlas

end AH.Mosaic
