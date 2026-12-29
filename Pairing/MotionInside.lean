module

public import Pairing.MotionOutside
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive fraction inside the tube, allowing additional failures under the auxiliary rates -/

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
variable {𝒮 : Finset (Finset B)} {a R : ℝ}
open Stopping

local notation "d₁" => Fintype.card I
local notation "J₀" => (3*Θ/4)
local notation "α₀" => floorMass I
local notation "y₀" => project g v

variable {H : ℝ}

theorem tube_width (I : Type) [Fintype I] :
    ∃ H : ℝ, 1 ≤ H ∧ leak I H ≤ floorMass I/8 := by
  let a := 4*(Fintype.card I:ℝ)*16^Fintype.card I
  let b := floorMass I/8
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 < b := div_pos (floor_pos I) (by norm_num)
  refine ⟨6+a/b,?_,?_⟩
  · linarith only [div_nonneg ha hb.le]
  have he : a * Real.exp (6-(6+a/b)) ≤ b := by
    rw [show 6-(6+a/b) = -(a/b) by ring,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _),mul_comm,← div_le_iff₀ hb]
    linarith only [Real.add_one_le_exp (a/b)]
  exact le_trans (le_of_eq (by unfold leak a; ring)) he

theorem inside_end (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 1 ≤ σ) (hL : σ ≤ L)
    (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2) (hc : Ordered 𝒮) (hj : joins 𝒮 u J₀)
    (hv : ∀ i, 2*Θ*p i = (v i:ℝ)) (hV : ∀ i, |(v i:ℝ)| ≤ slowness I * σ^2)
    (hm : mesh I u ≤ α₀/(4*σ^d₁)) (hH : leak I H ≤ α₀/8) (hR : 2*(H*σ) ≤ L)
    {E : Word B I → Prop}
    (he : restricted (drift p) u (fun w => E w ∧ dest δ w = y₀) ≤ α₀/8/σ^d₁) :
    α₀/4/σ^d₁ ≤ restricted (drift p) u
      (fun w => (tube 𝒮 p v u (H*σ) w ∧ ¬E w) ∧ dest δ w = y₀) := by
  have hs' := zero_lt_one.trans_le hs
  have h₁ (b) : u b*intensity (drift p) ≤ 1 := by rw [drift_total,mul_comm]; exact hl b
  have h₂ : loss (drift p) u = mesh I u := by simp only [loss,mesh,drift_total,mul_comm]
  have h := at_mean g (drift_nn hp) hu h₁ hs hL ht ht' hv hV (h₂.le.trans hm)
  rw [← div_div] at h
  let F (w : Word B I) := outside 𝒮 p u J₀ (H*σ) w
  have hx : restricted (drift p) u (fun w => F w ∧ dest δ w = y₀) ≤ α₀/8/σ^d₁ :=
    (leak_end g hp hu hl hs hL ht ht' hc H y₀).trans (div_le_div_of_nonneg_right hH (by positivity))
  have hb := (union_pair (E := fun w => (F w ∨ E w) ∧ dest δ w = y₀) (drift_nn hp) hu
    (P := fun w => F w ∧ dest δ w = y₀) (Q := fun w => E w ∧ dest δ w = y₀)
    (fun _ hw => hw.1.imp (fun h => ⟨h,hw.2⟩) (fun h => ⟨h,hw.2⟩))).trans (add_le_add hx he)
  apply le_trans _ (retain_end (P := fun w => F w ∨ E w) (drift_nn hp) hu y₀
    (fun _ hw hn => ⟨tube_of_join g hR hv hj hw (not_or.mp hn).1,(not_or.mp hn).2⟩))
  exact le_trans (le_of_eq (by ring)) (sub_le_sub h hb)

end AH.Census.Group.Heat.Motion
