module

public import Pairing.BandBuffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A criterion for physical resampling from the observed marks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Panel
open Wick.Patch Records Wick.Clock.ArrayCore
def comparison {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ] {N : ℕ}
    (δ : I → X) (t U μ β : ℝ) (a : I) (T T' : Record X N)
    (A : σ → Wick.Clock.Placed (Depth N (width X I)) X)
    (A' : τ → Wick.Clock.Placed (Depth N (width X I)) X) (b : ℝ) :=
  let L := lines δ t U μ β T
  let L' := lines δ t U μ β T'
  Stable (spacetime δ t U μ β a T) (spacetime δ t U μ β a T')
    (origin L A) (position L A) (origin L' A') (position L' A') b

end AH.Sweep.Panel

namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore

variable {T' : Record X (side n)} {χ : Node X I (side n) → ℝ} {m : ℕ}
  {s d : Strip X I (side n)}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "𝒜₂" => display e I F c S D T' L

variable {Z₀ : Finset X} {a b' : Fin (side n)} {K' : ℕ} {ν η : ℝ}
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

local notation "τ₀" => (β*scale t U)
variable {i₀ : I}
local notation "M₁" => spacetime δ t U μ β i₀ T
local notation "M₂" => spacetime δ t U μ β i₀ T'
variable [Fintype J] {E₀ : ℝ} {M : ℕ}

open Wick.Patch

def crossingCost (d M m size : ℕ) (E y : ℝ) :=
  reduction y m * (2 * size + M * E * degree d * y^100 / 2)

set_option maxHeartbeats 800000 in
theorem Prepared.stable (r : Ribbon S D L) (p : Prepared e δ F c S D T K L h t U β η)
    (p' : Prepared e δ F c S D T' K' L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
    (hμ : μ = chem d₀ t U ν) (hη : 0 < η) (he : η ≤ 1/2)
    (hw : Group.width F M) (hd : Simple δ) (hy : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h) (hS : duration S τ₀ ≤ E₀)
    (g : sameClock T T') (hq : padding e δ F c Z₀ m) (hb : guardsTime D L m a b')
    (hz : ∀ u x b, T u = some (x,b) → T' u ≠ some (x,b) → x ∈ Z₀ ∧ a < u ∧ u ≤ b')
    (hm : (M₁).det ≠ 0) {b : ℝ} (hc : crossingCost d₀ M m Z₀.card E₀ Y ≤ b)
    (hcost : 2 * (b * burden M₁ (origin Λ 𝒜) (position Λ 𝒜)) ≤ 1) :
    Sweep.Panel.comparison δ t U μ β i₀ T T' 𝒜 𝒜₂ b := by
  have ha : Scan e δ F c S D T K L h := ⟨hd,r.fill.1,p.clean.read⟩
  have ha' : Scan e δ F c S D T' K' L h := ⟨hd,r.fill.1,p'.clean.read⟩
  have h₀ := dilate_spec ht hU
  obtain ⟨hr,hu,_,ht'⟩ := small_parameters ht hU h₀ hn hv hy
  rw [← hμ] at ht'
  have hμ' : |μ+U/2| ≤ t :=
    (le_mul_of_one_le_right (abs_nonneg _) hr).trans ht'
  have h₁ : η ≤ 1 := by linarith only [he]
  have h₂ := r.covered (t := t) (U := U) (μ := μ) (β := β) ha p.clean.join (loss_count hg p.loss h₁) hq hb
  have h₃ := r.covered (t := t) (U := U) (μ := μ) (β := β) ha' p'.clean.join (loss_count hg p'.loss h₁) hq hb
  have h₄ := (flip_in_zone (I := I) g hz).1
  obtain ⟨hs,hs'⟩ := ha.same_sets (t := t) (U := U) (μ := μ) (β := β) ha' (ha.regular ht hU hβ hg p.loss hη he hu)
    (ha'.regular ht hU hβ hg p'.loss hη he hu) g h₄ h₂ h₃
  have hx : 0 ≤ reduction Y m := by
    have := hg.wide
    unfold reduction; positivity
  have hc' : reduction Y m * (2 * Z₀.card + Sweep.Panel.charge I t β (spread I T 𝒜 univ)) ≤ b := by
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (whole_charge (I := I) (D := spread I T 𝒜 univ) (S := S) ht hβ hU h₀ (ha.volume hw) hS)) hx).trans hc
  have ht₁ := ha.estimate ht hU hβ hn hv hμ hy hw hS hg p.loss hη he i₀
  have ht₂ := ha'.estimate ht hU hβ hn hv hμ hy hw hS hg p'.loss hη he i₀
  have hs₀ := screening (N := side n) (μ := μ) (t := t) (U := U) (β := β) (b := b) (A := 𝒜) (A' := 𝒜₂) (T := T) (T' := T') (δ := δ) (D := Z₀)
    (l := (pinSlot X I a).val) (h := (pinSlot X I b').val) (a := i₀)
    (L := L) (k := m) hg.wide ht hβ hμ' ha.tiled ha'.tiled h₂ h₃ hs hs'
    (g.same_lines δ t U μ β) (h₄.affected g δ t U μ β i₀)
    (ha.inverse_decay ht hU hβ hn hv hμ hy hg p.loss hη he i₀)
    (ha'.inverse_decay ht hU hβ hn hv hμ hy hg p'.loss hη he i₀)
    ht₁.1 ht₂.1 hm hc' hcost
  exact hs₀

end AH.Census.Group
