module

public import Pairing.OpenDecay
public import Pairing.RectangleCost
import Mathlib.Tactic.Positivity

/-! # A region covered on both row and column grids -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Wick.Patch GibbsTrace Census.Group

variable {a : I} {L k : ℕ} {χ : Node X I N → ℝ}
local notation "M₁" => spacetime δ t U μ β a T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U


def deep (δ : I → X) (T : Record X N) {ι : Type} (r c : ι → Node X I N)
    (L k : ℕ) (χ : Node X I N → ℝ) :=
  ∀ z, χ z = 0 → ∃ f : X → ℕ, (∀ x y, neighbors δ x y → f x ≤ f y+1) ∧
    f z.2 = 0 ∧ ∀ v, radius I T L f z v ≤ k+1 → v ∈ Set.range r ∧ v ∈ Set.range c

theorem external_row (hh : Tiled ℛ Λ A) {i : Node X I N} (hi : i ∉ Set.range r₁)
    (x : Labels Λ A) (hx : M₁ i (c₁ x) ≠ 0) : close δ T L i (c₁ x) := by
  rw [split_spacetime,Matrix.add_apply,hh.right (fun j he => hi ⟨j,he⟩) x,zero_add] at hx
  exact near_pulse hx

theorem external_col (hh : Tiled ℛ Λ A) {i : Node X I N} (hi : i ∉ Set.range c₁)
    (x : Labels Λ A) (hx : M₁ (r₁ x) i ≠ 0) : close δ T L (r₁ x) i := by
  rw [split_spacetime,Matrix.add_apply,hh.left (fun j he => hi ⟨j,he⟩) x,zero_add] at hx
  exact near_pulse hx

theorem centered {z : Node X I N} {f : X → ℕ} (hz : f z.2 = 0) :
    radius I T L f z z = 0 := by simp [radius,hz,elapsed_self]

omit [Fintype X] [Fintype I] in
theorem neighbors.flip {x y : X} (h : neighbors δ x y) : neighbors δ y x := by
  rcases h with he|⟨l,hl⟩
  · exact .inl he.symm
  exact .inr ⟨l,hl.symm⟩

theorem swap_radius {z u : Node X I N} {f : X → ℕ}
    (hf : ∀ x y, neighbors δ x y → f x ≤ f y+1)
    (hz : f z.2 = 0) :
    ∃ g : X → ℕ, (∀ x y, neighbors δ x y → g x ≤ g y+1) ∧
      g u.2 = 0 ∧ radius I T L f z u = radius I T L g u z := by
  refine ⟨fun x => f u.2 - f x,fun x y h => ?_,Nat.sub_self _,?_⟩
  · have := hf _ _ h.flip
    change f u.2 - f x ≤ f u.2 - f y + 1
    omega
  have he : elapsed (age I T u) (age I T z) = elapsed (age I T z) (age I T u) :=
    Nat.add_comm _ _
  simp [radius,hz,he]

variable [LinearOrder σ] [Fintype σ] (hs : shielded δ t U μ β T A L a) (hy : 1 ≤ dilate t U)

include hs hy

theorem shielded.at_distance (i j : Labels Λ A)
    (f : X → ℕ) (hf : ∀ x y, neighbors δ x y → f x ≤ f y+1)
    (hz : f (r₁ j).2 = 0) (hd : k ≤ radius I T L f (r₁ j) (c₁ i)) :
    |(pulled Λ A M₁)⁻¹ i j| * (Y^10)^k ≤ 2*Y^163 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hy) hd)
    (abs_nonneg _)).trans (hs i j f hf hz)

theorem shielded.uniform (i j : Labels Λ A) :
    |(pulled Λ A M₁)⁻¹ i j| ≤ 2*Y^163 := by
  simpa only [pow_zero,mul_one] using
    hs.at_distance hy i j (fun _ => 0) (fun _ _ _ => Nat.zero_le _) rfl (Nat.zero_le _)

end AH.Sweep.Panel
