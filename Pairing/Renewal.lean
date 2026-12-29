module

public import Pairing.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Squared lengths of runs between successive hits of a clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

abbrev Bits (m : ℕ) := Fin m → Bool

def tail {m : ℕ} (x : Bits (m+1)) : Bits m := fun i => x i.succ

/-- Length of the run next to the left boundary. A hit cuts just to its right. -/
def run : {m : ℕ} → Bits m → ℝ
  | 0,_ => 0
  | _+1,x => if x 0 then 1 else 1 + run (tail x)

/-- All run lengths with a leftmost run kept open until the last step. -/
def closed : {m : ℕ} → Bits m → List ℝ
  | 0,_ => []
  | _+1,x => if x 0 then run (tail x) :: closed (tail x) else closed (tail x)

def runs {m : ℕ} (x : Bits m) := run x :: closed x

def power {m : ℕ} (x : Bits m) := ((runs x).map (fun l => l^2)).sum

def cons {m : ℕ} (b : Bool) (x : Bits m) : Bits (m+1) :=
  Fin.cons b x

variable {m : ℕ} (p : ℝ) (x : Bits m)

@[simp] theorem tail_cons (b : Bool) : tail (cons b x) = x := by
  funext i; simp [tail,cons]

@[simp] theorem run_cons (b : Bool) :
    run (cons b x) = if b then 1 else 1 + run x := by
  rw [run,tail_cons]
  simp [cons]

theorem power_step (b : Bool) :
    power (cons b x) = power x + (2*run (cons b x)-1) := by
  rw [power,power,runs,runs,closed,tail_cons,run_cons]
  cases b <;> simp [cons] <;> ring

theorem length_sum {m : ℕ} (x : Bits m) : (runs x).sum = m := by
  induction m with
  | zero => simp [runs,run,closed]
  | succ m ih =>
    have h := ih (tail x)
    simp only [runs,List.sum_cons] at h
    rw [runs,run,closed]
    split <;> simp only [List.sum_cons,Nat.cast_add,Nat.cast_one,← h] <;> ring

def trial (b : Bool) : ℝ := if b then p else 1-p

def w := ∏ i, trial p (x i)

def E (f : Bits m → ℝ) := ∑ x, w p x * f x

theorem recurse (f : Bits (m+1) → ℝ) :
    E p f = E p (fun x => p*f (cons true x)+(1-p)*f (cons false x)) := by
  rw [E,← Equiv.sum_comp (Fin.consEquiv (n := m) fun _ => Bool),Fintype.sum_prod_type,
    Fintype.sum_bool,E,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [w,w,w,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,trial,Bool.false_eq_true,ite_false,
    ite_true,cons]
  ring

theorem w_nn (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ w p x := by
  apply prod_nonneg
  intro i _
  unfold trial
  split <;> simp [hp,hp']

theorem normalized (m : ℕ) : ∑ x : Bits m, w p x = 1 := by
  unfold w
  rw [← Fintype.prod_sum (f := fun _ : Fin m => trial p)]
  simp [trial]

theorem E_const (m : ℕ) (c : ℝ) : E p (fun _ : Bits m => c) = c := by
  rw [E,← Finset.sum_mul,normalized,one_mul]

theorem E_linear (f : Bits m → ℝ) (c d : ℝ) :
    E p (fun x => c+d*f x) = c + d*E p f := by
  simp only [E,mul_add,sum_add_distrib,← Finset.sum_mul,normalized,one_mul]
  simp_rw [mul_left_comm (w p _) d,← Finset.mul_sum]

theorem E_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Bits m → ℝ} (h : ∀ x, f x ≤ g x) :
    E p f ≤ E p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (w_nn p x hp hp')

end AH.Renewal
