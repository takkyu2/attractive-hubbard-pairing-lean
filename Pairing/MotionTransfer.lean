module

public import Pairing.MotionChange
public import Pairing.MotionFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Diffusive transfer of a restricted bridge mass between two drifts -/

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

local notation "d₁" => Fintype.card I
variable {p' : I → ℝ} {D c : ℝ}

def transfer (I : Type) [Fintype I] (c D : ℝ) :=
  c^2 / (Real.exp (Fintype.card I * D^2) * (16:ℝ)^Fintype.card I)

theorem transfer_pos (I : Type) [Fintype I] (hc : 0 < c) (D : ℝ) :
    0 < transfer I c D := by unfold transfer; positivity

theorem slow_le (I : Type) [Fintype I] : slowness I ≤ 1 := by
  have h : floorMass I ≤ 1 :=
    pow_le_one₀ (by positivity) (by
      rw [div_le_one (by norm_num)]
      exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (by norm_num))
  rw [slowness,div_le_one (by positivity)]
  exact h.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))

omit [Fintype I] in
theorem drift_diff (h : ∀ i, |p i-p' i| ≤ q) (j : Dir I) :
    |drift p j - drift p' j| ≤ q := by
  rcases j with ⟨i,b⟩
  cases b <;> simp only [drift,AH.offset,Bool.false_eq_true,↓reduceIte,add_sub_add_left_eq_sub,
    neg_sub_neg,abs_sub_comm (p' i)] <;> exact h i

theorem penalty_le (hσ : 0 < σ) (ht' : T ≤ 4*σ^2)
    (hp' : ∀ i, |p' i| ≤ 1/2) (h : ∀ i, |p i-p' i| ≤ D/(4*σ)) :
    T * tariff (drift p) (drift p') ≤ d₀ * D^2 := by
  have hs (j) : 1/2 ≤ drift p' j := by linarith only [(drift_range hp' j).1]
  exact (mul_le_mul ht' (tariff_le hs (drift_diff h))
    (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) ((by norm_num :
      (0:ℝ) ≤ 1/2).trans (hs j))) (by positivity)).trans_eq (by field_simp)

include g in
theorem transfer_event
    (hp : ∀ i, |p i| ≤ 1/2) (hp' : ∀ i, |p' i| ≤ 1/2)
    (h : ∀ i, |p i-p' i| ≤ D/(4*σ)) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hσ : 0 < σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    {P : Word B I → Prop} {y : X} (hy : ∀ w, P w → dest δ w = y)
    (hc : 0 ≤ c) (hw : c/σ^d₁ ≤ restricted (drift p) u P) :
    transfer I c D / σ^d₁ ≤ restricted (drift p') u P := by
  have hr (j) : 1/2 ≤ drift p j := by linarith only [(drift_range hp j).1]
  have hs (j) : 1/2 ≤ drift p' j := by linarith only [(drift_range hp' j).1]
  have hs' (j) : drift p' j ≤ 2 := by linarith only [(drift_range hp' j).2]
  have he := endpoint_change g hr hs hs' hu hl hσ hL ht hy
  have hi := penalty_le hσ ht' hp' h
  have hz := (pow_le_pow_left₀ (by positivity) hw 2).trans (he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) (by positivity))
    (restricted_nn (fun j => (by norm_num : (0:ℝ) ≤ 1/2).trans (hs j)) hu P)))
  apply le_of_mul_le_mul_right _ (show 0 < Real.exp (d₀*D^2)*(16/σ)^d₁ by positivity)
  apply le_trans _ hz
  rw [transfer,div_pow (16:ℝ)]
  exact le_of_eq (by field_simp)

end AH.Census.Group.Heat.Motion
