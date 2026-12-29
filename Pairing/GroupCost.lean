module

public import Pairing.GroupEvents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time integrated cost of a collection of region probes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J C B : Type} [Fintype J] [Fintype B] (F : J → C) {n : ℕ} (S : Finset (Coord n))
  (k : Coord n → C → ℝ) (τ D d : ℝ) (M : ℕ)

def power (h : Coord n → ℝ) := (∑ i ∈ S, h i ^ 2) * (dt (side n) * τ)

def ceilingCost (J : Type) [Fintype J] :=
  (Fintype.card (Fock J):ℝ) * (Real.exp (unitCost d M (Fintype.card J)
    (Fintype.card J) * D) * (4*Fintype.card (Fock J))^(border S).card)

theorem effort_sum {I : Type} [Fintype I] :
    dt (side n) * ((∑ i ∈ S, effort (I := I) F (k i) M)*τ) =
    4*Fintype.card J*duration S τ +
    4096*(Fintype.card I:ℝ)^2*M*∑ j, power S τ (fun i => k i (F j)) := by
  simp only [effort,unitCost,sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,
    power,duration,← Finset.sum_mul]
  rw [sum_comm]
  ring

theorem cost_le {I : Type} [Fintype I] (hd : duration S τ ≤ D)
    (hk : ∀ c, power S τ (fun i => k i c) ≤ D) :
    totalCost (I := I) F S k M τ ≤ ceilingCost S D (Fintype.card I) M J := by
  unfold totalCost ceilingCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp,effort_sum,unitCost,add_mul,mul_assoc (_*(M:ℝ)) (Fintype.card J:ℝ) D]
  apply add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using sum_le_sum (s := univ) (fun j _ => hk (F j))

variable [Fintype C] (K : C → B → Coord n → ℝ)

theorem sum_le {I : Type} [Fintype I] (hd : duration S τ ≤ D)
    (hk : ∀ c b, power S τ (K c b) ≤ D) :
    ∑ ω, totalCost (I := I) F S (combine K ω) M τ ≤
      (Fintype.card B:ℝ)^Fintype.card C * ceilingCost S D (Fintype.card I) M J := by
  simpa [Fintype.card_fun] using sum_le_sum (s := univ) fun (ω : C → B) _ =>
    cost_le (I := I) F S (combine K ω) τ D M hd (fun c => hk c (ω c))

end AH.Census.Group
