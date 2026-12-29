module

public import Pairing.ContactPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short-time contact with a list of visited points in any dimension -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)
local notation "d₁" => Fintype.card I
variable {K M : ℝ} {m : ℕ}

variable (danger : Finset B → X → Prop)

theorem no_jumps (δ : I → X) (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) :
    Real.exp (-(intensity r)*Θ) ≤ massAt δ r u 0 := by
  let w : Word B I := fun _ => none
  apply le_trans _ (single_le_sum (f := fun s => if dest δ s = 0 then law r u s else 0)
    (fun s _ => by split; exact law_nn hr hu _; exact le_rfl) (mem_univ w))
  have he : dest δ w = 0 := by simp [dest,w,direction]
  rw [ite_eq_left he,law,Finset.mul_sum,Real.exp_sum]
  simp [chance,w]

local notation "R₀" => returns window site dues δ (drift p) u

theorem short_return (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (ha : ∀ i, 0 ≤ dues i)
    (a : Log B I) (i : A) (he : site i = walked δ a.1 a.2) (h : a.1 ⊆ window i)
    (ht : elapsed u (window i) - elapsed u a.1 ≤ q) (hi : 1 ≤ dues i) :
    Real.exp (-(2*d₀)*q) ≤ R₀ a := by
  rw [returns]
  apply le_trans _ (single_le_sum (f := fun j =>
    dues j * later δ (drift p) u a (window j) (site j))
    (fun j _ => mul_nonneg (ha j) (later_nn (drift_nn hp) hu _ _ _)) (mem_univ i))
  apply le_trans _ (le_mul_of_one_le_left (later_nn (drift_nn hp) hu _ _ _) hi)
  rw [later,ite_eq_left h,he,sub_self]
  apply le_trans _ (no_jumps δ (drift_nn hp) (keep_nn hu _))
  have he' : elapsed u (window i \ a.1) = elapsed u (window i) - elapsed u a.1 := by
    rw [eq_sub_iff_add_eq,elapsed,elapsed,elapsed,sum_sdiff h]
  rw [keep_total,he',drift_total]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (by positivity)))

theorem short_contact (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (ha : ∀ i, 0 ≤ dues i)
    (hs : 0 < σ) (hL : σ ≤ L) (hc : Ordered 𝒮)
    (ht : ∀ S ∈ 𝒮, 2*σ^2 ≤ Θ - elapsed u S)
    (h₁ : ∀ i, 0 < dues i → 4 ≤ elapsed u (window i))
    (h₂ : ∀ i, 0 < dues i → elapsed u (window i) ≤ 4*(L:ℝ)^2)
    (h : ∀ S ∈ 𝒮, ∀ x, danger S x → ∃ i, site i = x ∧ S ⊆ window i ∧
      elapsed u (window i) - elapsed u S ≤ q ∧ 1 ≤ dues i) (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter danger δ) w ∧ dest δ w = y) ≤
      budget g window site dues p u / Real.exp (-(2*d₀)*q) * (8/σ)^d₁ := by
  have hr : ∀ a ∈ first none 𝒮 (encounter danger δ), Real.exp (-(2*d₀)*q) ≤ R₀ a := by
    intro a ha'
    have hh := (mem_filter.mp ha').2
    obtain ⟨i,hi,hs',ht',hi'⟩ := h _ hh.1 _ hh.2.1
    exact short_return window site dues hp hu ha a i hi hs' ht' hi'
  exact (hit_cost_end g window site dues (drift_half hp) hu hl hs hL hc ht
    (encounter_local danger δ) ha (Real.exp_pos _) hr y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (budget_le g window site dues hp hu hl ha h₁ h₂)
        (Real.exp_pos _).le) (by positivity))

end AH.Census.Group.Heat.Motion
