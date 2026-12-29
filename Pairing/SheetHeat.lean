module

public import Pairing.PathGauge
public import Pairing.ParkExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Soft log weights for the exact product of tilted integer packets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

def quadratic (ζ a b x : ℝ) := a + b*x - ζ*x^2

theorem quadratic_soft {ζ : ℝ} (hz : ζ ≤ softness) (a b : ℝ) : Soft (quadratic ζ a b) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv he
  have ht := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) hu) hv) (sq_nonneg (x-y))
  have hh : v = 1-u := by linarith
  simp only [quadratic,smul_eq_mul]
  rw [hh] at ht ⊢
  linarith

def heat (G : Dial (Bond n)) (hz : G.ζ ≤ softness) (F : Finset (Bond n)) (a₀ : Field n) :
    Medium n where
  pot e := if e ∈ F then quadratic G.ζ 0 0 else quadratic G.ζ
    (Real.log (Tie.coeff (G.n e) (a₀ e)) - 2*G.δ - Real.log (Tie.normal G.h G.ζ))
    (Tie.slope (G.n e) (a₀ e))
  soft _ := by split <;> exact quadratic_soft hz _ _
  shift := 0

def kernel (G : Dial (Bond n)) (F : Finset (Bond n)) (a₀ : Field n) (e : Bond n) :=
  if e ∈ F then Tie.tail G.ζ else Tie.packet (G.n e) G.h G.δ G.ζ (a₀ e)

theorem kernel_weight (G : Dial (Bond n)) (F : Finset (Bond n)) (a₀ : Field n) (e : Bond n) :
    Weight (kernel G F a₀ e) := by
  unfold kernel
  split
  · exact Tie.tail_weight G.hz
  exact Tie.packet_weight _ _ _ G.hz _

theorem heat_eq (hz : G.ζ ≤ softness) (F : Finset (Bond n)) (a₀ u : Field n) :
    (heat G hz F a₀).w (realFlow u) = ∏ e, kernel G F a₀ e (u e) := by
  rw [Medium.w,boltz,composed,Real.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ F
  · simp [kernel,heat,quadratic,Tie.tail,he,realFlow,neg_mul]
  simp only [kernel,heat,ite_eq_right he,realFlow,quadratic]
  rw [← Real.exp_log (Tie.packet_pos ..),Tie.packet_log]
  congr 1
  ring

theorem heat_weight (hz : G.ζ ≤ softness) (F : Finset (Bond n)) (a₀ : Field n) :
    Weight (fun u : Field n => (heat G hz F a₀).w (realFlow u)) := by
  simp_rw [heat_eq]
  exact weight_product (D := fun _ => ℤ) (w := kernel G F a₀) (kernel_weight G F a₀)

theorem heat_product (hz : G.ζ ≤ softness) (a₀ : Field n) (hu : ∀ e ∈ F, u e = 0) :
    (heat G hz F a₀).w (realFlow u) = Kit.product G F a₀ u := by
  rw [heat_eq,← prod_mul_prod_compl F,prod_eq_one (fun e he => ?_),one_mul]
  · trans ∏ e ∈ Fᶜ, Tie.packet (G.n e) G.h G.δ G.ζ (a₀ e) (u e)
    · exact prod_congr rfl fun e he => by rw [kernel,ite_eq_right (mem_compl.mp he)]
    unfold Kit.product
    congr 5
    exact Subsingleton.elim ..
  simp [kernel,he,Tie.tail,hu _ he]

end AH.Park
