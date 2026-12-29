module

public import Pairing.DummyEnvelope
public import Pairing.ThinRecords
import Mathlib.Tactic.Positivity

/-! # Truncated equal-time conventions and deterministic bounds for repeated labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

variable {q : ℝ} {R : Record X n}
local notation "M" => spacetime δ t U μ β i R
local notation "P" => board δ t U μ β i R

theorem read_bound (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hq : 0 < q)
    (hr : q ≤ |(M).det|) (v w : Fin n) (hne : v ≠ w) (x y : X) :
    |M⁻¹ (tick (width X I) v,x) (tick (width X I) w,y)| ≤ envelope X I β t / q := by
  have he : (ordered P).trace = (M).det := by
    rw [grid_value,← empty_trace _ _ _ _ _ _ _ (fun _ => 1),probe_empty]
  have hs : |Wick.swap v w| = 1 := by unfold Wick.swap; split <;> simp
  rw [grid_entry _ _ _ _ _ _ _ _ _ hne,abs_neg,probe,he,abs_mul,abs_mul,hs,one_mul,
    abs_inv,div_eq_inv_mul]
  exact mul_le_mul (one_div_le_one_div_of_le hq hr |> fun h => by simpa only [one_div] using h) (source_trace ht hβ hμ δ i R v w x y) (abs_nonneg _) (by positivity)

def distinctRead (δ : I → X) (t U μ β : ℝ) (i : I) (R : Record X n)
    (v w : Fin n) (x y : X) : ℝ :=
  if v = w then 0 else (spacetime δ t U μ β i R)⁻¹
    (tick (width X I) v,x) (tick (width X I) w,y)

theorem distinct_bound (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hq : 0 < q)
    (hr : q ≤ |(M).det|) (v w : Fin n) (x y : X) :
    |distinctRead δ t U μ β i R v w x y| ≤ envelope X I β t / q := by
  unfold distinctRead
  split
  · rw [abs_zero]; unfold envelope; positivity
  exact read_bound ht hβ hμ hq hr _ _ ‹_› _ _

variable {k : ℕ}

def slice (δ : I → X) (t U μ β : ℝ) (i : I) (R : Record X n)
    (v w : Fin k → Fin n) (x y : Fin k → X) : SqR (Fin k) :=
  Matrix.of fun a b => distinctRead δ t U μ β i R (v a) (w b) (x a) (y b)

theorem slice_eq (v w : Fin k → Fin n) (x y : Fin k → X)
    (hd : ∀ a b, v a ≠ w b) :
    slice δ t U μ β i R v w x y = M⁻¹.submatrix (nodes I v x) (nodes I w y) := by
  ext a b
  exact ite_eq_right (hd a b)

theorem slice_bound (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hq : 0 < q)
    (hr : q ≤ |(M).det|) (v w : Fin k → Fin n) (x y : Fin k → X) :
    |(slice δ t U μ β i R v w x y).det| ≤ (k * (envelope X I β t / q))^k := by
  refine (det_rows _).trans ?_
  have hs := Finset.prod_le_prod₀ (s := univ)
    (fun a _ => sum_nonneg (s := univ) fun b _ =>
      abs_nonneg (distinctRead δ t U μ β i R (v a) (w b) (x a) (y b)))
    (fun a _ => sum_le_sum (fun b _ => distinct_bound ht hβ hμ hq hr (v a) (w b) (x a) (y b)))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,prod_const] using! hs

end AH.Sweep
