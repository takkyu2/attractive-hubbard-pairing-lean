module

public import Pairing.SliceSwap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact covariance factorization inside a fixed list of tickets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas Stack

variable {I Y E C K : Type} {u v : E → C} {p : Bool → K × C}
  {d : Y → K × C} {r : I ≃ Y} {a : I → Tag Y (K × E) (K × C)}
  {b : I → Bool} {i : I} {k : K}
local notation "A₀" => Tickets u v p d a

variable [Fintype I] [Fintype Y]
local notation "m₁" => (Fintype.card A₀:ℝ)

def otherMean (u v : E → C) (p : Bool → K × C) (d : Y → K × C)
    (a : I → Tag Y (K × E) (K × C)) (k : K) (g : (I → Option Y) → ℝ) :=
  (∑ x : Tickets u v p d a, g (hidePlane k d x.val.1)) / Fintype.card (Tickets u v p d a)

theorem ticket_joint (k : K) (f : (E → ℤ) → ℝ) (g : (I → Option Y) → ℝ) :
    (∑ x : A₀, f (plane k (flow a x.val.2)) * g (hidePlane k d x.val.1)) =
      ∑ x : A₀, f (plane k (flow a x.val.2)) * otherMean u v p d a k g := by
  let X := fun x : A₀ => f (plane k (flow a x.val.2))
  let G := fun x : A₀ => g (hidePlane k d x.val.1)
  by_cases h : Nonempty A₀
  · have hc : 0 < m₁ := by exact_mod_cast Fintype.card_pos
    have hs := Equiv.sum_comp (trade (u := u) (v := v) (p := p) (d := d) (a := a) k)
      (fun z => X z.1 * G z.1)
    have he : ∑ z : A₀ × A₀, X z.1 * G z.2 = ∑ z : A₀ × A₀, X z.1 * G z.1 := by
      refine Eq.trans (sum_congr rfl fun z _ => ?_) hs
      change X z.1 * G z.2 = X (exchangeAt k z.1 z.2) * G (exchangeAt k z.1 z.2)
      rw [show X (exchangeAt k z.1 z.2) = X z.1 by unfold X; rw [exchange_flow],
        show G (exchangeAt k z.1 z.2) = G z.2 by unfold G; rw [exchange_hide]]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
    simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at he
    change (∑ x : A₀, X x*G x) = ∑ x : A₀, X x * ((∑ y : A₀, G y)/m₁)
    rw [← sum_mul,← mul_div_assoc,eq_div_iff hc.ne',mul_comm _ m₁,he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have : IsEmpty A₀ := not_nonempty_iff.mp h
  simp

theorem sum_tickets (u v : E → C) (p : Bool → K × C) (d : Y → K × C)
    (P : I → Tag Y (K × E) (K × C) → ℝ) (a : I → Tag Y (K × E) (K × C))
    (f : (I ≃ Y) → (I → Bool) → ℝ) :
    (∑ r, ∑ b, mass (Stack.lift K u) (Stack.lift K v) p d P (shut I) r a b * f r b) =
      (∏ i, P i (a i)) * ∑ x : Tickets u v p d a, f x.val.1 x.val.2 := by
  let test := fun z : (I ≃ Y) × (I → Bool) =>
    fits (Stack.lift K u) (Stack.lift K v) p d a (shut I) z.2 z.1
  have hh : Opened a (shut I) none := rfl
  have he : ∑ z ∈ univ.filter test, f z.1 z.2 =
      ∑ z : Tickets u v p d a, f z.val.1 z.val.2 :=
    sum_subtype _ (by simp : ∀ z, z ∈ univ.filter test ↔ test z)
      (fun z => f z.1 z.2)
  rw [sum_filter,Fintype.sum_prod_type] at he
  rw [← he]
  simp only [deal _ _ _ _ _ hh,bit,test,mul_sum,mul_assoc,ite_mul,one_mul,zero_mul]

end AH.Label
