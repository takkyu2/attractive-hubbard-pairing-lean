module

public import Pairing.CurrentCost
public import Pairing.SplitDecay
public import Pairing.PanelScreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The microscopic inverse pays both a buffer and the original two spatial profiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

theorem pulse_span (h : Λ u v ≠ 0) :
    length g (π₀ u) (π₀ v) ≤ 1 := by
  have ht := (link_time h).1
  simp only [length,labelAt,ht,sub_self,show rad (0 : Coord m) = 0 by simp [rad],add_zero]
  exact near_site g (near_pulse (L := 0) h).1

include he hk

set_option maxHeartbeats 700000 in
theorem physical_locality
    (hy : 256 ≤ Y) (hL : 8*L+1 ≤ k)
    (ht : (occupiedSteps T).card ≤ L) (ht' : (occupiedSteps T').card ≤ L)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    (hd : ∀ u v, M₀ u v ≠ M₂ u v → χ u = 0) :
    Located M₀ M₂ r₁ c₁ r₂ c₂ χ π₀ P₀ (leak Y a) := by
  intro u hu v hv x y p q hx hy' hz
  have hv' : v ∉ Set.range c₂ := by rw [← hc]; exact hv
  have h := attenuate (by linarith : 1 ≤ Y) hh hh' hp hp' hc hg hg' fence_binary hd
  have h₁ := h u hu v hv x y p q hx hy' hz
  let R₁ := Panel.radius I T L (separation g (r₁ p).2) (r₁ p) (c₁ x)
  let R₂ := Panel.radius I T' L (separation g (r₂ y).2) (r₂ y) (c₂ q)
  refine divide_decay (n := length g (π₀ u) (π₀ (r₁ p)))
    (m := length g (π₀ (r₁ p)) (π₀ v)) (r := R₁) (s := R₂) hy h₁ ?_ ?_
  · rw [pow_add,mul_mul_mul_comm,sq]
    have hp₀ : 0 < Y := by linarith
    exact mul_le_mul (hg x p _ (space_lip g _) (separation_self g _))
      (hg' q y _ (space_lip g _) (separation_self g _))
      (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)
  rw [split_spacetime,Matrix.add_apply,hh.right (fun j he => hu ⟨j,he⟩) x,zero_add] at hx
  rw [split_spacetime,Matrix.add_apply,hh'.left (fun j he => hv' ⟨j,he⟩) y,zero_add] at hy'
  have h₂ := pulse_span (m := m) (k := k) g hx
  have h₃ := pulse_span (m := m) (k := k) g hy'
  have h₄ := defect_near g he hk hd hz
  have h₅ := length_age (m := m) g hL ht (r₁ p) (c₁ x)
  have h₆ := length_age (m := m) g hL ht' (r₂ y) (c₂ q)
  rw [length_swap] at h₅ h₆
  have h₇ := length_triangle g (π₀ u) (π₀ (c₁ x)) (π₀ (r₁ p))
  have h₈ := length_triangle g (π₀ (r₁ p)) (π₀ (c₂ q)) (π₀ v)
  have h₉ := length_triangle g (π₀ (c₂ q)) (π₀ (r₂ y)) (π₀ v)
  unfold R₁ R₂
  omega

end AH.Sweep.Beacon
