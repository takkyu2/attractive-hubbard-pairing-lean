module

public import Pairing.MotionTube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two-sided exit probability at a fixed periodic endpoint -/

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
local notation "J₀" => 3*Θ/4

include g in
theorem outside_end (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (ht : 2*σ^2 ≤ Θ) (hc : Ordered 𝒮) (R : ℝ) (y : X) :
    restricted (drift p) u (fun w => outside 𝒮 p u J₀ R w ∧ dest δ w = y) ≤
      2 * tail I J₀ q R * (16/σ)^d₁ := by
  have he : 2*(σ/2)^2 ≤ Θ-J₀ := by linarith only [ht]
  have h₁ := wide_end g hp hq hq' hu hl (half_pos hs) ((half_le_self hs.le).trans hL)
    (early_order hc u J₀) (fun _ h => (mem_filter.mp h).2) he R y
  have h₂ := wide_end g hp hq hq' hu hl (half_pos hs) ((half_le_self hs.le).trans hL)
    (late_order hc u J₀) (fun _ h => (mem_filter.mp h).2) he R y
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by rw [show 8/(σ/2)=16/σ by ring]; ring))
  exact union_pair (drift_nn hp) hu fun _ hw => Or.imp (fun h => ⟨h,hw.2⟩)
    (fun h => ⟨h,hw.2⟩) hw.1

def leak (I : Type) [Fintype I] (H : ℝ) :=
  4*(Fintype.card I:ℝ)*Real.exp (6-H)*16^Fintype.card I

variable {H : ℝ}

include g in
theorem leak_end (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 1 ≤ σ) (hL : σ ≤ L)
    (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2) (hc : Ordered 𝒮) (H : ℝ) (y : X) :
    restricted (drift p) u (fun w => outside 𝒮 p u J₀ (H*σ) w ∧ dest δ w = y) ≤
      leak I H/σ^d₁ := by
  have hs' := zero_lt_one.trans_le hs
  apply (outside_end g hp (by positivity : 0 ≤ 1/σ) ((div_le_one hs').mpr hs)
    hu hl hs' hL ht hc (H*σ) y).trans
  have h : -(1/σ * (H*σ)-2*(1/σ)^2*J₀) ≤ 6-H := by
    field_simp
    linarith only [ht']
  unfold tail leak
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr h) (show 0 ≤ 2*d₀ by positivity))
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (16/σ)^d₁)).trans_eq ?_
  rw [div_pow]
  ring

end AH.Census.Group.Heat.Motion
