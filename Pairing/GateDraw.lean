module

public import Pairing.GateGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Different ordered pairs have independent finite threshold choices -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Gate
open Cubic.RayPath
variable {R I : Type} {m : ℕ} [NeZero m] {x : ℝ} {i j : Fin m}

variable [DecidableEq R] [Fintype R]

theorem product (j : B → R) (hj : Injective j) (P : B → Fin m → Prop) (q : B → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hc : ∀ b, ∑ i, bit (P b i) ≤ q b * m) (U : Finset B) :
    fair (R → Fin m) (fun f => bit (∀ b ∈ U, P b (f (j b)))) ≤ ∏ b ∈ U, q b := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  induction U using Finset.induction_on with
  | empty => simp [bit,Mean.const]
  | @insert b U hb ih =>
    let V (f : R → Fin m) := bit (∀ a ∈ U, P a (f (j a)))
    let F (f : R → Fin m) := bit (P b (f (j b)))
    have he : ∀ f x, V (update f (j b) x) = V f := by
      intro f x
      have hu (a : B) (ha : a ∈ U) : j a ≠ j b := fun h => hb (hj h ▸ ha)
      unfold V
      exact congrArg bit (propext (forall_congr' fun a => forall_congr' fun ha =>
        by rw [update_of_ne (hu a ha)]))
    have ha (f : R → Fin m) : ∑ x, F (update f (j b) x) ≤ q b * m := by
      simpa only [F,update_self] using hc b
    have hh := slot_bound (Y := fun _ : R => Fin m) (j b)
      (show ∀ f, 0 ≤ V f from fun _ => bit_nn _) he ha
    have hv (f : R → Fin m) : bit (∀ a ∈ insert b U, P a (f (j a))) = V f * F f := by
      rw [forall_mem_insert,bit_and,mul_comm]
    simp only [hv,prod_insert hb]
    rw [Fintype.card_fin,show 1/(m:ℝ)*(q b*m*fair (R → Fin m) V) =
      q b * fair (R → Fin m) V by field_simp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ih (hq _))

end Gate
end AH.Veil
