module

public import Pairing.MosaicDetect
public import Pairing.ScopeGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for a menu of contact tests on each recording -/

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
local notation "𝕭₅" => (Record X N₆)

variable {N₈ : ℕ} {σ₈ C₈ D₈ : ℝ} {α₈ : Type} [Fintype α₈]
    {ψ₈ : C → α₈ → (Nodes I (netRadius I N₈ C₈) × Nodes I (netRadius I N₈ C₈)) →
      X → Record X (AH.side n') → ℝ}
local notation "𝕮₀" => (Motion.allowance I N₈ σ₈)
local notation "𝕮₁" => (modifier I N₈ σ₈)
local notation "𝕮₂" => (Real.exp (-(netLog I N₈)))
local notation "𝕮₃" => (Touch δ t U μ β H i G M K L' a k' Z₁ S₀)

set_option maxHeartbeats 1200000 in
theorem net_test [Fintype C] (h : 𝑮₅) (hr : r ≤ B)
    (hb : 𝕭₁) (hf : 𝕭₂) (hm : 𝕭₃)
    (hh : s₂.val = s₁.val + 2*short θ N₆) (ht : s₂.val+2*Fintype.card X ≤ N₆)
    (hz : Broad I N₈ σ₈ D₈) (hd : Scanning I N₈ C₈)
    (hj : ∀ c, (Fintype.card α₈:ℝ)*s c ≤ Real.exp (netLog I N₈))
    (hs : ∀ c, 0 ≤ s c) (hρ : 0 ≤ ρ₄)
    (hc : ∀ T c, Q T c → capped G (𝑎₅ r c) z₀ w κ₄ T)
    (h₁ : ∀ c, ∀ E₄ : Finset 𝕭₅, (∀ T ∈ E₄, Q T c) →
      ∀ l j, 𝕮₃ (S₁ c) (S₂ c) (𝑎₅ B c) (𝑎₅ r c) s₁ s₂ z₀ E₄ (ψ₈ c l j)
        (Heat.bias (w:ℝ)) ρ₄ 𝕮₁ 𝕮₀ (s c))
    (h₂ : ∀ T c, Q T c → ¬(fun c₈ T₈ => ∀ l j, ∑ x ∈ 𝑎₅ r c₈, ψ₈ c₈ l j x T₈ ≤ 𝕮₀) c T) :
    UniformTest ((σ₆).law hm.positive) d B Q (2*3*𝕮₂) := by
  refine batch hm (by norm_num) (by positivity) ?_
  intro S hS hD
  let _ : Nonempty ↥S := hS.to_subtype
  let E₄ := univ.filter fun T => ∀ c ∈ S, Q T c
  have he T (hT : T ∈ E₄) (c : ↥S) : Q T c.val := (mem_filter.mp hT).2 _ c.property
  have ha := smaller_disk hr hD
  have h₃ c := h₁ (Subtype.val (c : ↥S)) E₄ (fun T hT => he T hT c)
  rw [← Fintype.card_coe S]
  exact hb.scan_tail (α := fun _ : ↥S => α₈) (ψ := fun x => ψ₈ x.val)
    (P₀ := fun x => (fun c₈ T₈ => ∀ l j, ∑ x ∈ 𝑎₅ r c₈, ψ₈ c₈ l j x T₈ ≤ 𝕮₀) x.val) (s := fun x => s x.val)
    (A.regions_apart G o h A.measure (fun _ _ => le_rfl) hD)
    (regions_disjoint A.measure hD) (regions_disjoint A.measure ha)
    (A.separated_points o G h ha) hh ht hf (fun T hT c => hc T _ (he T hT c))
    h₃ hz hd (fun c => hj c.val) (fun c => hs c.val) hρ (Subset.refl E₄)
    (fun _ _ _ he' => he') (fun T hT c => h₂ _ _ (he T hT c))

end Atlas

end AH.Mosaic
