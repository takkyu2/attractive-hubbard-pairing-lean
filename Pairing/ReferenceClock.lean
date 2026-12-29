module

public import Pairing.MajorHistory
public import Pairing.SafeRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # An independent categorical law for local pin clocks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {J : Type} [Fintype J] (z : Fock J) (a u : ℝ) {n : ℕ}

def tick : Mark J → ℝ
  | none => 1/(1+u*a*Fintype.card J)
  | some p => if z.1 p.1 = p.2 then u*a/(1+u*a*Fintype.card J) else 0

variable {a u}

theorem tick_nn (ha : 0 ≤ a) (hu : 0 ≤ u) (p : Mark J) : 0 ≤ tick z a u p := by
  cases p with
  | none => rw [tick]; positivity
  | some p => rw [tick]; split <;> positivity

theorem tick_sum (a u : ℝ) (f : Option J → ℝ) :
    ∑ p, f (Option.map Prod.fst p) * tick z a u p =
    (f none + ∑ j, f (some j) * (u*a))/(1+u*a*Fintype.card J) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.map_none,Option.map_some,tick]
  have he (j : J) :
      ∑ v : Bool, f (some j) * (if z.1 j = v then u*a/(1+u*a*Fintype.card J) else 0) =
      f (some j) * (u*a/(1+u*a*Fintype.card J)) := by
    rw [← Finset.mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)]
  simp only [he,← mul_div_assoc,mul_one,← Finset.sum_div,add_div]

theorem tick_one (ha : 0 ≤ a) (hu : 0 ≤ u) : ∑ p, tick z a u p = 1 := by
  have he := tick_sum z a u (fun _ => 1)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card J:ℝ),
    div_self (by positivity : 1 + u*a*Fintype.card J ≠ 0)] at he
  exact he

def watch (z : State J n) (a : ℝ) (R : Tape n J) :=
  ∏ k, tick (z (k-1)) a (dt (side n)) (R k)

theorem watch_one (z : State J n) (ha : 0 ≤ a) : ∑ R, watch z a R = 1 := by
  have hu : 0 ≤ dt (side n) := by unfold dt; positivity
  unfold watch
  rw [← Fintype.prod_sum]
  simp only [tick_one _ ha hu,prod_const_one]

theorem watch_nn (z : State J n) (ha : 0 ≤ a) (R : Tape n J) : 0 ≤ watch z a R :=
  prod_nonneg (fun _ _ => tick_nn _ ha (by unfold dt; positivity) _)

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (e : J ↪ X)
  (δ : I → X) (w : Fock J) (b l : ℝ)

theorem price_ac (ha : 0 < a) (hu : 0 < u) (p : Mark J) :
    tick z a u p = 0 → price e δ z w a b u l p = 0 := by
  cases p with
  | none => rw [tick]; exact fun h => False.elim ((by positivity : 0 < 1/(1+u*a*Fintype.card J)).ne' h)
  | some p =>
    rw [tick,price,fee]
    split
    · exact fun h => False.elim ((by positivity : 0 < u*a/(1+u*a*Fintype.card J)).ne' h)
    rename_i h
    simp [accepts,h]

theorem law_ac (z : State J n) (ha : 0 < a) (R : Tape n J) :
    watch z a R = 0 → law e δ a b l z R = 0 := by
  intro h
  obtain ⟨k,hk,h₀⟩ := prod_eq_zero_iff.mp h
  exact prod_eq_zero hk (price_ac _ e δ _ b l ha (by unfold dt side; positivity) _ h₀)

end AH.Census
