module

public import Pairing.RiskWalk
public import Pairing.RiskQueues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining exogenous small witnesses with the initial independent random mask -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

def initial (D : MapData n Ω) (o : Ω) (Q : List (Request n)) :=
  (Q.map fun a => bit (D.alarm o a)+rare).prod

theorem initial_nn (D : MapData n Ω) (o : Ω) (Q : List (Request n)) :
    0 ≤ initial D o Q := by
  induction Q with
  | nil => exact zero_le_one
  | cons a Q ih => exact mul_nonneg (add_nonneg (bit_nn _) rare_pos.le) ih

theorem initial_cons (D : MapData n Ω) (o : Ω) (a : Request n) (Q : List (Request n)) :
    initial D o (a::Q) = (bit (D.alarm o a)+rare)*initial D o Q := rfl

theorem initial_le (hs : Scheme μ D) (o : Ω) (hv : Valid 0 Q) :
    checks D o Q * (∏ x ∈ (Q.map Prod.snd).toFinset, (bit (x ∈ D.sites o)+rare)) ≤
      initial D o Q := by
  induction Q with
  | nil => simp [initial,checks]
  | cons a Q ih =>
    have hn := List.nodup_cons.mp (separate_nodup hv.1)
    have ht : Valid 0 Q :=
      ⟨(List.pairwise_cons.mp hv.1).2,fun b hb => hv.2 _ (List.mem_cons_of_mem _ hb)⟩
    rw [List.map_cons,List.toFinset_cons,prod_insert (by simpa using hn.1),initial_cons,
      show checks D o (a::Q) = bit (D.clear o a)*checks D o Q by rfl,mul_mul_mul_comm]
    apply mul_le_mul _ (ih ht)
      (mul_nonneg (checks_nn ..) (prod_nonneg (fun _ _ => add_nonneg (bit_nn _) rare_pos.le)))
      (add_nonneg (bit_nn _) rare_pos.le)
    by_cases he : D.clear o a
    · rw [bit_true he,one_mul]
      apply add_le_add_left
      have ha : a = (0,a.2) := Prod.ext (Nat.eq_zero_of_le_zero
        (hv.2 a (List.mem_cons_self ..))) rfl
      exact bit_mono (by rw [ha] at he ⊢; exact hs.start o _ he)
    rw [bit_false he,zero_mul]
    exact add_nonneg (bit_nn _) rare_pos.le

theorem first_roll (hs : Scheme μ D) (o : Ω) (hv : Valid 0 Q) :
    walk (expanded (atom (D.sites o))) 0 (fun H => due D (o,H) Q) ≤ initial D o Q := by
  rw [walk_zero]
  change roll (univ : Finset (Site n)).toList
    (fun F => due D (o,fun _ => D.sites o ∪ F) Q) ≤ _
  simp only [due_eq,init_joint,Mean.scale]
  exact (mul_le_mul_of_nonneg_left
    (roll_union (nodup_toList _) (fun x _ => mem_toList.mpr (mem_univ x)) _) (checks_nn ..)).trans
      (initial_le hs o hv)

end AH.Risk
