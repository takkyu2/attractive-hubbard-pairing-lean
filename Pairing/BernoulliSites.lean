module

public import Pairing.RenewalTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Categorical clocks as the no-collision part of independent Bernoulli clocks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ}

def bitMap (i : Option J) (j : J) : Bool := decide (i = some j)

def single (x : ℝ) (i : Option J) :=
  (if i = none then 1 else 2*x)/(1+2*x*Fintype.card J)

def multiplier (J : Type) [Fintype J] (x : ℝ) :=
  (1+2*x)^Fintype.card J/(1+2*x*Fintype.card J)

omit [Fintype J] in
theorem bit_injective : Function.Injective (bitMap (J := J)) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => simpa [bitMap] using congrFun h k
  | some k =>
    have he := congrFun h k
    simp [bitMap] at he
    exact he.symm

theorem coin (x : ℝ) (hx : 0 ≤ x) (i : Option J) :
    single x i = multiplier J x * ∏ j, trial (hit x) (bitMap i j) := by
  have he (j) : trial (hit x) (bitMap i j) =
      (if i = some j then 2*x else 1)/(1+2*x) := by
    simp only [trial,bitMap,decide_eq_true_eq,hit]
    split
    · rfl
    field_simp
    ring
  have hs : ∏ j, (if i = some j then 2*x else 1) = if i = none then 1 else 2*x := by
    cases i <;> simp
  simp_rw [he]
  rw [prod_div_distrib,hs,prod_const,card_univ,multiplier,single]
  field_simp

theorem independent (x : ℝ) (hx : 0 ≤ x) (F : J → Bits m → ℝ)
    (hf : ∀ j y, 0 ≤ F j y) :
    (∑ Y : Fin m → Option J, (∏ j, F j (fun i => bitMap (Y i) j)) * ∏ i, single x (Y i)) ≤
      (multiplier J x)^m * ∏ j, E (hit x) (F j) := by
  let D (Y : Fin m → Option J) := fun j i => bitMap (Y i) j
  have hd : Function.Injective D := by
    intro Y Z h
    funext i
    exact bit_injective (funext fun j => congrFun (congrFun h j) i)
  simp only [E]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image D)) ?_)
  · rw [sum_image hd.injOn]
    apply sum_le_sum
    intro Y _
    apply le_of_eq
    simp only [coin x hx,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,w,D]
    rw [prod_comm (s := (univ : Finset J)) (t := (univ : Finset (Fin m)))]
    ring
  intro Y _ _
  exact mul_nonneg (by unfold multiplier; positivity)
    (prod_nonneg fun j _ => mul_nonneg (w_nn _ _ (by unfold hit; positivity) (hit_le hx)) (hf _ _))

end AH.Renewal
