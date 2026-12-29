module

public import Pairing.GridMoment
public import Pairing.Transition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A mesh-independent trace bound at fixed volume and temperature -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

theorem word_bound {ι : Type} [Fintype ι] [DecidableEq ι] {P : Fin n → SqR ι}
    {r : ℝ} (h : ∀ j, Bound (P j) (Real.exp r)) :
    Bound (ordered P) (Real.exp (n*r)) := by
  induction n with
  | zero => simp [ordered]; exact unit_bound _
  | succ n ih =>
    rw [ordered,List.ofFn_succ,List.prod_cons,Nat.cast_succ,add_mul,one_mul,
      add_comm _ r,Real.exp_add]
    exact (h 0).mul (ih (P := fun j => P j.succ) (fun j => h j.succ)) (by positivity) (by positivity)

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem charge_rate (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (l : Index X I) :
    |rate t (μ+U/2) β l| ≤ β*t := by
  cases l
  · simp [rate,abs_of_pos (mul_pos hβ ht)]
  simp [rate,abs_mul,abs_of_pos hβ,mul_le_mul_of_nonneg_left hμ hβ.le]

theorem letter_envelope (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (δ : I → X) (i : I) (R : Record X n) (j : Fin n) :
    Bound (board δ t U μ β i R j) (Real.exp (width X I*(dt n*(β*t)))) := by
  have hu : 0 ≤ dt n := by unfold dt; positivity
  rw [board,← run_init]
  cases R j with
  | some p =>
    rw [run_pin]
    refine Bound.mono (r := 1) ?_ (Real.one_le_exp (by positivity))
    rcases p with ⟨x,_|_⟩
    · change Bound (1-occ x) 1
      rw [← f_ft]; exact (f_bound x).unit_mul (f_bound x).transp
    change Bound (occ x) 1
    rw [← ft_f]; exact transfer_bound ..
  | none =>
    unfold run
    apply word_bound
    intro k
    simp only [program,drive_zero,shear]
    have hh := (unit_bound (Bits X)).add ((transfer_bound (head δ (order X I k))
      (tail δ (order X I k))).scale (dt n * rate t (μ+U/2) β (order X I k)))
    refine hh.mono ?_
    rw [mul_one,abs_mul,abs_of_nonneg hu,add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left (charge_rate ht hβ hμ _) hu) le_rfl).trans (Real.add_one_le_exp _)

omit [AddCommGroup X] in
theorem source_bound (v w : Fin n) (x y : X) (j : Fin n) :
    Bound (source v w x y j) 1 := by
  unfold source
  split
  · exact (f_bound x).transp
  split
  · exact f_bound y
  exact unit_bound _

def envelope (X I : Type) [Fintype X] [Fintype I] (β t : ℝ) :=
  Fintype.card (Bits X) * Real.exp (width X I*(β*t))

theorem source_trace (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (δ : I → X) (i : I) (R : Record X n) (v w : Fin n) (x y : X) :
    |(ordered (fun j => board δ t U μ β i R j * source v w x y j)).trace| ≤ envelope X I β t := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_le v.val).trans_lt v.isLt))
  have hh := word_bound (P := fun j => board δ t U μ β i R j * source v w x y j)
    (r := width X I*(dt n*(β*t))) (fun j => by
      simpa only [mul_one] using (letter_envelope ht hβ hμ δ i R j).mul
        (source_bound v w x y j) (by positivity) zero_le_one)
  rw [dt,mul_left_comm (n:ℝ),mul_inv_cancel_left₀ hn] at hh
  exact abs_le.mpr ⟨neg_le.mp (by rw [← trace_neg]; exact Wire.trace_bound hh.neg),
    Wire.trace_bound hh⟩

end AH.Sweep
