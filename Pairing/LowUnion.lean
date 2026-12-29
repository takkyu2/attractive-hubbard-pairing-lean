module

public import Pairing.LowEnds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An orientation cost of two per edge, with no independence across incident edges -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

variable {J : Type} {S : Finset J} {B T : ℝ}

variable {m k : ℕ} {H R : Finset E} {t : E → ℤ}

namespace Contract
variable (h : Contract u v p d K P G η)
include h

theorem combine (w : I → Option Bool) (r : I ≃ Y) (S : Finset J)
    (A : (I → Tag Y E C) → (E → ℤ) → Prop)
    (X : J → (I → Tag Y E C) → (E → ℤ) → Prop)
    (hh : ∀ a t, A a t → ∃ j ∈ S, X j a t) (M : ℝ)
    (hb : ∀ j ∈ S, trials u v p d P w r (fun a t => bit (X j a t)) ≤ M) :
    trials u v p d P w r (fun a t => bit (A a t)) ≤ S.card * M := by
  refine le_trans ?_ ((sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  unfold trials
  rw [sum_comm (s := S)]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := S)]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nn _ _ _ _ P h.pos ..)
  dsimp only
  by_cases hx : A a (flow a b)
  · obtain ⟨j,hj,he⟩ := hh _ _ hx
    refine le_trans ?_ (single_le_sum (fun j _ => bit_nn (X j a (flow a b))) hj)
    rw [bit_true hx,bit_true he]
  rw [bit_false hx]
  exact sum_nonneg fun _ _ => bit_nn _

theorem starving (w : I → Option Bool) (r : I ≃ Y) (B : ℝ)
    (m k : ℕ) (R : Finset E) :
    trials u v p d P w r (fun a t => bit (R ⊆ starved u v a B m k t)) ≤
      (2*Low.price η B (k+(m:ℝ))) ^ R.card * raw K w r := by
  have hh := h.combine w r R.powerset (fun a t => R ⊆ starved u v a B m k t)
    (fun H a t => loss u v a B m k t (fun e => decide (e ∈ H)) R)
    (fun _ _ ha => starved_loss ha) _ (fun H _ => h.lossy w r B m k (fun e => decide (e ∈ H)) R)
  rwa [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow] at hh

end Contract
end AH.Label
