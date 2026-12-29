module

public import Pairing.ContactFront
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First contact with a moving set from one-time mass and later visits -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)

def potential (δ : I → X) (r : Dir I → ℝ) (u : B → ℝ) :=
  ∑ i, dues i * massAt δ r (keep (window i) u) (site i)

def returns (δ : I → X) (r : Dir I → ℝ) (u : B → ℝ) (a : Log B I) :=
  ∑ i, dues i * later δ r u a (window i) (site i)

local notation "Π₀" => potential window site dues δ r u
local notation "R₀" => returns window site dues δ r u
local notation "P₀" => prefixMass (draw r u)
variable {c : ℝ}

theorem cover_cost (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hd : Front D)
    (ha : ∀ i, 0 ≤ dues i) (h : ∀ a ∈ D, c ≤ R₀ a) :
    (∑ a ∈ D, P₀ a) * c ≤ Π₀ := by
  rw [Finset.sum_mul]
  have hp := draw_sub hr hu
  apply (sum_le_sum fun a he => mul_le_mul_of_nonneg_left (h a he) (prefix_nn hp.1 a)).trans
  simp only [returns,Finset.mul_sum]
  rw [sum_comm,potential]
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hit_partition hr hu hd (window i) (site i)) (ha i))
  rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (mul_left_comm ..)

def hit (𝒮 : Finset (Finset B)) (F : Finset B → Word B I → Prop) (w : Word B I) :=
  ∃ S ∈ 𝒮, F S w

local notation "D₀" => first none 𝒮 F

theorem hit_cost (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hc : Ordered 𝒮)
    (hf : Stopping.Local F) (ha : ∀ i, 0 ≤ dues i) (hc' : 0 < c)
    (h : ∀ a ∈ D₀, c ≤ R₀ a) : restricted r u (hit 𝒮 F) ≤ Π₀ / c := by
  have hd := first_front none hc hf
  apply le_trans _ ((le_div_iff₀ hc').mpr (cover_cost window site dues hr hu hd ha h))
  have he : hit 𝒮 F = Stopping.present D₀ := funext fun w => propext (first_hit none hf w).symm
  rw [he]
  exact hd.union (draw_sub hr hu)

include g in
theorem hit_cost_end (hr : ∀ j, 1/2 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hc : Ordered 𝒮)
    (ht : ∀ S ∈ 𝒮, 2*σ^2 ≤ Θ - elapsed u S)
    (hf : Stopping.Local F) (ha : ∀ i, 0 ≤ dues i) (hc' : 0 < c)
    (h : ∀ a ∈ D₀, c ≤ R₀ a) (y : X) :
    restricted r u (fun w => hit 𝒮 F w ∧ dest δ w = y) ≤ Π₀/c * (8/σ)^Fintype.card I := by
  have hd := first_front none hc hf
  have hr' (j) : 0 ≤ r j := (by norm_num : (0:ℝ) ≤ 1/2).trans (hr j)
  have he : hit 𝒮 F = Stopping.present D₀ := funext fun w => propext (first_hit none hf w).symm
  rw [he]
  exact (future_sum g hr hu hl hs hL hd (fun _ ha => ht _ (mem_filter.mp ha).2.1) y).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hc').mpr
      (cover_cost window site dues hr' hu hd ha h)) (by positivity))

end AH.Census.Group.Heat.Motion
