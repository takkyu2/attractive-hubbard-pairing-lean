module

public import Pairing.RiskStart
public import Pairing.RiskRedeem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint induction from the initial law and a one-point survival estimate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

theorem start_list (hs : Scheme μ D) (hv : Valid 0 Q) (hc : Safe Q C) :
    μ (fun o => initial D o Q * marks D o C) ≤ priceOf baseFee Q * priceOf fine C := by
  induction Q generalizing C with
  | nil =>
    simp only [show ∀ o, initial D o [] = 1 from fun _ => rfl,price_nil,one_mul]
    exact hs.joint _ hc.pair
  | cons a Q ih =>
    have ht : Valid 0 Q :=
      ⟨(List.pairwise_cons.mp hv.1).2,fun b hb => hv.2 _ (List.mem_cons_of_mem _ hb)⟩
    have h₁ := ih ht (hc.alarm hv.1)
    have h₂ := mul_le_mul_of_nonneg_left (ih ht hc.tail) rare_pos.le
    have h₃ := mul_le_mul_of_nonneg_right fine_start (credit Q C)
    have he : a.1 = 0 := Nat.eq_zero_of_le_zero (hv.2 _ (List.mem_cons_self ..))
    rw [← μ.scale] at h₂
    rw [price_cons,he,mul_assoc]
    refine le_trans ?_ h₃
    refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq ?_)
    · rw [← μ.add]
      exact le_of_eq (μ.congr fun o => by rw [initial_cons,marks_cons]; ring)
    rw [price_cons,he]
    ring

theorem zero_paid (hs : Scheme μ D) : PaidUp D 0 (state μ D 0) := by
  intro Q C hv hc
  refine le_trans ?_ (start_list hs hv hc)
  rw [state_eq]
  refine μ.mono fun o => ?_
  simp only [Mean.scale_right]
  exact mul_le_mul_of_nonneg_right (first_roll hs o hv) (marks_nn ..)

theorem full (hs : Scheme μ D) (j : ℕ) : PaidUp D j (state μ D j) := by
  induction j with
  | zero => exact zero_paid hs
  | succ _ ih => exact promote hs ih

def Survival (A : Law n) := ∀ j x, walk (expanded A) j (fun H => bit (x ∈ H j)) ≤ price j

theorem Scheme.survival (hs : Scheme μ D) : Survival (μ.map D.sites) := by
  intro j x
  have hl := full hs j [(j,x)] [] ⟨List.pairwise_singleton ..,by simp⟩ ⟨by simp,by simp⟩
  simp only [due_cons,due_nil,marks_nil,price_cons,price_nil,mul_one] at hl
  have hd := hs.dirty j x
  rw [← state_raw μ D j] at hd
  rw [state_project]
  refine le_trans ?_ ((add_le_add hl hd).trans (by unfold baseFee; linarith [price_pos j]))
  rw [← Mean.add]
  apply Mean.mono
  intro p
  by_cases he : D.clear p.1 (j,x)
  · rw [alive,bit_true he,one_mul,bit_false (not_not.mpr he),add_zero]; exact le_rfl
  simp only [alive,bit_false he,zero_mul,zero_add,bit_true he]
  exact bit_le _

end AH.Risk
