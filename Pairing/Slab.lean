module

public import Pairing.ClockComparison

/-! # Restricted observations in an arbitrary family of time intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open GibbsTrace Records

variable {n : ℕ} {X I J : Type} [Fintype X] [Fintype J] (e : J ↪ X)
  (S : Finset (Coord n))

def live (i : Coord n) := i ∈ S ∨ i+1 ∈ S

def rim (i : Coord n) := i ∉ S ∧ (live S (i-1) ∨ live S i)

def border := univ.filter (rim S)

def sentinel (J : Type) : Fock J := (fun _ => false,fun _ => false)

def classify (i : Coord n) (a : Fock X) := if live S i then restrict e a else sentinel J

def screen (i : Coord n) (z : Fock J) : Op X :=
  diagonal (fun a => if classify e S i a = z then 1 else 0)

def shown (i : Coord n) (p : Mark X) := if i ∈ S then observe e p else none

theorem on_site {i : Coord n} (hi : live S i) (z : Fock J) :
    screen e S i z = select e z := by simp [screen,classify,hi,select]

theorem off_site {i : Coord n} (hi : ¬ live S i) (z : Fock J) :
    screen e S i z = if sentinel J = z then 1 else 0 := by
  ext a b
  simp only [screen,classify,ite_eq_right hi,Matrix.ite_apply,diagonal_apply,Matrix.one_apply,
    Matrix.zero_apply]
  split_ifs <;> simp

theorem screen_bound (i : Coord n) (z : Fock J) : Bound (screen e S i z) 1 := by
  by_cases hi : live S i
  · rw [on_site _ _ hi]; exact select_bound ..
  rw [off_site _ _ hi]
  split
  · exact unit_bound _
  simp [Bound]

theorem resolve_band (T : Coord n → Op X) :
    (Wire.cycleProd T).trace =
    ∑ z : State J n, (Wire.cycleProd
      (fun k => screen e S (k-1) (z (k-1)) * T k * screen e S k (z k))).trace := by
  simp only [Wire.cycle_trace]
  rw [sum_comm (s := univ) (t := univ) (f := fun z : State J n => _)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (fun i => classify e S i (a i))]
  · simp [screen,diagonal_mul,mul_diagonal]
  · intro z _ h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    change z k ≠ classify e S k (a k) at hk
    apply prod_eq_zero (mem_univ k)
    rw [screen,screen,Matrix.mul_diagonal,ite_eq_right (Ne.symm hk),mul_zero]
  simp

variable [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β u : ℝ)

def panel (i : Coord n) (p : Mark J) :=
  ∑ q, if shown e S i q = p then raw δ t U μ β u q else 0

omit [Fintype J] in
theorem panel_open {i : Coord n} (hi : i ∈ S) (p : Mark J) :
    panel e S δ t U μ β u i p = visible e δ t U μ β u p := by
  simp [panel,shown,hi,visible]

omit [Fintype J] in
theorem panel_closed {i : Coord n} (hi : i ∉ S) (p : Mark J) :
    panel e S δ t U μ β u i p = if p = none then Wire.stepM (H δ t U μ) (u*β) else 0 := by
  cases p <;> simp only [panel,shown,ite_eq_right hi,ite_true,reduceCtorEq,ite_false,total_raw,sum_const_zero]

end AH.Census
