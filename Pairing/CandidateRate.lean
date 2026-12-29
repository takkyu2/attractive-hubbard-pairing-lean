module

public import Pairing.ChoiceWeight
public import Pairing.TrimCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rate law after all candidate-window selections -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {n : ℕ} {B X I J C : Type} [Fintype B] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {A : B → Bin n} {R : Tape n J} {j k : J}
  {F : J → C} {c : C} {L K h : ℕ} {x y D η t U β : ℝ}

theorem Legible.trimmed (hl : Legible e δ F c A R K L h x η)
    (hf : Fine D η y) (hg : GapScales x y L h) (hη : 0 < η)
    (hj : F j = c) (hk : F k = c) (hn : j ≠ k)
    (b : B) (hm : lowerTime D y ≤ x*(A b).len) :
    |x*squared (A b) R j k h - (A b).len| < 4*η*(A b).len := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hl.rates b hj hk hn)
  obtain ⟨h₃,h₄⟩ := trim (hl.read.pins b) hj hk h
  have hv := (mul_le_mul_of_nonneg_left h₄ hg.pos.le).trans (hf.loss hg hη hm)
  rw [abs_lt]
  refine ⟨by linarith only [h₁,hv],?_⟩
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hg.pos.le,
    mul_nonneg hη.le (Nat.cast_nonneg (A b).len)]

def calibrated (F : J → C) (c : C) (A : B → Bin n) (R : Tape n J) (h : ℕ) (t U β η : ℝ) :=
  ∀ b j k, F j = c → F k = c → j ≠ k →
    |jumpMass (A b) R j k h t β - duration (A b).indices (β*scale t U)| <
      4*η*duration (A b).indices (β*scale t U)

theorem Legible.physical (hl : Legible e δ F c A R K L h (dt (side n)*(β*U/2)) η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hf : Fine D η (dilate t U))
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hη : 0 < η) (hm : ∀ b, D ≤ duration (A b).indices (β*scale t U)) :
    calibrated F c A R h t U β η := by
  intro b j k hj hk hn
  have hh := mul_le_mul_of_nonneg_right (hm b)
    (show 0 ≤ dilate t U ^ 200 by positivity)
  rw [(physical_scale n ht hU β).measure,Bin.size] at hh
  have hv := hl.trimmed hf hg hη hj hk hn b (by unfold lowerTime; linarith only [hh])
  have he : duration (A b).indices (β*scale t U) =
      dt (side n)*(β*scale t U)*(A b).len := by rw [duration,Bin.size]; ring
  have hd : 0 < dt (side n)*(β*scale t U) := by unfold dt scale; positivity
  rw [mass_exact _ _ _ _ _ ht hU,he,← mul_sub,abs_mul,abs_of_pos hd,
    mul_left_comm (4*η)]
  exact mul_lt_mul_of_pos_left hv hd

omit [Fintype B] in
theorem calibrated.positive (ha : calibrated F c A R h t U β η) (hη : 4*η ≤ 1)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (b : B) (hj : F j = c) (hk : F k = c) (hn : j ≠ k) :
    0 < jumpMass (A b) R j k h t β := by
  have hd : 0 ≤ duration (A b).indices (β*scale t U) := by unfold duration dt scale; positivity
  linarith only [(abs_lt.mp (ha b j k hj hk hn)).1,mul_le_mul_of_nonneg_right hη hd]

end AH.Census.Group
