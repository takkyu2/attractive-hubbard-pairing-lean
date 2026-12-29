module

public import Pairing.IndependentTails
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Recovery of the pair rate from the microscopic two-site clock spacings -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [DecidableEq J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : (J × Bool) ↪ X) (i : I) {δ : I → X} {t U μ β ε η : ℝ}
  {n m : ℕ} (s : Fin m ↪ Coord n)

def jumpWeight (t β : ℝ) (R : Tape n (J × Bool)) (j : J) :=
  (dt (side n)*β*t)^2 * Renewal.power (pattern s R j)

def badRate (t U β η : ℝ) (R : Tape n (J × Bool)) :=
  ∏ j, if η * duration (bin s) (β*scale t U) ≤
    |jumpWeight s t β R j - duration (bin s) (β*scale t U)| then (1:ℝ) else 0

theorem rate_event (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (η : ℝ) :
    badRate (J := J) s t U β η =
    joint_test s (fun _ => Renewal.missed (dt (side n)*(β*U/2)) η) := by
  funext R
  let d := dt (side n)*(β*scale t U)
  have hd : 0 < d := by unfold d dt scale side; positivity
  have he : duration (bin s) (β*scale t U) = d*m := by
    rw [duration,bin,card_image_of_injective _ s.injective,card_univ,Fintype.card_fin]
    unfold d; ring
  have hf : (dt (side n)*β*t)^2 = d*(dt (side n)*(β*U/2)) := by
    unfold d scale
    field_simp
  unfold badRate joint_test
  apply prod_congr rfl
  intro j _
  dsimp only [Renewal.missed]
  rw [jumpWeight,he,hf,mul_assoc d,← mul_sub,abs_mul,abs_of_pos hd,
    mul_left_comm η d]
  simp only [mul_le_mul_iff_right₀ hd]

theorem rate_bound (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hcold : 2048*(Fintype.card I:ℝ)^2*t ≤ U) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n L m : ℕ) (s : Fin m ↪ Coord n),
      N = side n → side n = L+L → 1 ≤ dt N*(β*U/2)*m →
      sample e (bin s) δ t U μ β i (badRate s t U β η) ≤ (2*Z δ t U μ β) *
        (Real.sqrt (2*(192/(dt N*(β*U/2)*m*η^2))^Fintype.card J) *
          tax (bin s) (J × Bool) 1 (β*scale t U) (Fintype.card I)) + ε := by
  have he := (Wire.dt_zero.mul_const (β*U/2)).const_mul 2
  simp only [zero_mul,mul_zero] at he
  filter_upwards [joint_two e i hs ht hU hμ hβ hcold hε,he.eventually (ge_mem_nhds hη),
    he.eventually (ge_mem_nhds zero_lt_one)] with N h ht' ha n L m s hn hl hm
  subst N
  rw [rate_event s ht hU hβ]
  apply h n L m s _ _ rfl hl (by unfold dt; positivity)
  · intro j y; unfold Renewal.missed; split <;> norm_num
  · intro j y; unfold Renewal.missed; split <;> norm_num
  exact fun _ => Renewal.tail_bound (by unfold dt side; positivity) ha ht' hm

end AH.Census
