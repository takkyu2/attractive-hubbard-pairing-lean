module

public import Pairing.ShadePay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform weighted cost per jump for a trajectory seen from its seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}

variable {M N A : Type} [Fintype M] [Fintype N] [Fintype A]
  {s : M → ℝ} {l : N → ℝ} {γ a b : ℝ}
local notation "w₀" => (0 : I → ℝ)
local notation "P₀" => price I (∑ m, s m) q * price I (∑ n, l n) q

theorem move_moment (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hs' : ∀ m, 2*d₀*s m ≤ 1) (i : M) :
    ∑ m, move (m i) * (run s w₀ m * excursion g q m) ≤
      debit I (s i) * price I (∑ m, s m) q := by
  apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (signs_le g hq hs m) (move_nn _)).trans
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have hh (a : I → Bool) : ∑ m, move (m i) * run s (wind q a) m ≤
      debit I (s i) * Real.exp ((∑ m, s m)*cost (wind q a)) :=
    (one_paid (P := fun b => tilt (s b) (wind q a)) i
      (fun _ _ => mul_nonneg (poisson_nn (hs _) _) (Real.exp_pos _).le) move_nn
      (move_price (wind_le hq hq' a) (hs i))).trans
        (mul_le_mul_of_nonneg_left (mgf (wind_le hq hq' a) hs hs') (debit_nn _ (hs i)))
  apply (sum_le_sum fun a _ => hh a).trans_eq
  simp only [cost_wind,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,price]
  ring

omit [NeZero L] in
theorem weighted_product (s : M → ℝ) (l : N → ℝ) (q : ℝ)
    (f : Word M I → ℝ) (h : Word N I → ℝ) :
    weighted g s l q (fun m n => f m * h n) =
      (∑ m, f m * (run s w₀ m * excursion g q m)) *
        ∑ n, h n * (run l w₀ n * excursion g q n) := by
  rw [Finset.sum_mul]
  simp only [weighted,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem move_left (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1) (i : M) :
    weighted g s l q (fun m _ => move (m i)) ≤ debit I (s i) * P₀ := by
  apply le_trans _ ((mul_le_mul (move_moment g hq hq' hs hs' i) (moment g hq hq' hl hl')
    (sum_nonneg fun _ _ => mul_nonneg (run_nn hl _ _) (Real.exp_pos _).le)
    (mul_nonneg (debit_nn _ (hs i)) (price_pos _ _ _).le)).trans_eq (mul_assoc ..))
  exact le_of_eq (by simpa [excursion] using weighted_product g s l q (fun m => move (m i)) (fun _ => 1))

theorem move_right (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1) (j : N) :
    weighted g s l q (fun _ n => move (n j)) ≤ debit I (l j) * P₀ := by
  apply le_trans _ ((mul_le_mul (moment g hq hq' hs hs') (move_moment g hq hq' hl hl' j)
    (sum_nonneg fun _ _ => mul_nonneg (move_nn _)
      (mul_nonneg (run_nn hl _ _) (Real.exp_pos _).le))
    (price_pos I _ _).le).trans_eq (mul_left_comm ..))
  exact le_of_eq (by simpa [excursion] using weighted_product g s l q (fun _ => 1) (fun n => move (n j)))

end AH.Census.Group.Heat.Motion
