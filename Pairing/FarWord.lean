module

public import Pairing.FarMoves
public import Pairing.HeatWindows
public import Pairing.TimeFleet
public import Pairing.BridgeWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A partial bridge with two designated moves and a long displacement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)

variable {n : ℕ} [Fintype B] {D : B → Bin n} {A : Finset B} {x y : X}
    {H R τ : ℝ} {b c : B}
local notation "w₀" => (0 : I → ℝ)
local notation "u₀" => ticks (partialBins D A) τ
local notation "v₀" => ticks D τ

def trip (b c : B) (w : Word B I) := move (w b) * move (w c)

omit [Fintype I] [Fintype B] in
theorem trip_nn (b c : B) (w : Word B I) : 0 ≤ trip b c w :=
  mul_nonneg (move_nn _) (move_nn _)

theorem trip_bound (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ v₀ m) (hs' : ∀ m, 2*d₀*v₀ m ≤ 1)
    (hH : partTime D A τ ≤ H) (hb : b ≠ c) (hr : R ≤ mileage g (y-x)) :
    bridgeWord (partialBins D A) δ τ x y (trip b c) ≤
      debit I (v₀ b) * debit I (v₀ c) * (price I H q * Real.exp (-(q*R))) := by
  have ht (a : B) : 0 ≤ u₀ a ∧ u₀ a ≤ v₀ a := by
    unfold ticks
    rw [partialBins.time]
    split
    · exact ⟨hs _,le_rfl⟩
    exact ⟨le_rfl,hs _⟩
  have h₁ := moves_moment g hq hq' (fun m => (ht m).1)
    (fun m => le_trans (mul_le_mul_of_nonneg_left (ht m).2 (by positivity)) (hs' m)) hb
  have h₂ (a : B) : debit I (u₀ a) ≤ debit I (v₀ a) :=
    mul_le_mul_of_nonneg_left (ht a).2 (by positivity)
  have h₃ : price I (∑ a, u₀ a) q ≤ price I H q := by
    unfold price ticks
    rw [partialBins.total]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hH (by positivity))) (by positivity)
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h₁.trans
    (mul_le_mul (mul_le_mul (h₂ _) (h₂ _) (debit_nn _ (ht _).1) (debit_nn _ (hs _)))
      h₃ (price_pos ..).le (mul_nonneg (debit_nn _ (hs _)) (debit_nn _ (hs _)))))
      (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [word_as_run]
  have hw := run_nn (fun m => (ht m).1) w₀ w
  change (if afterAll δ x w = y then trip b c w else 0) * _ ≤
    trip b c w * (_ * excursion g q w) * _
  split
  next he =>
    have he' : dest δ w = y-x := by rw [← he,show afterAll δ x w = x+dest δ w by rfl,add_sub_cancel_left]
    rw [← mul_assoc,mul_assoc _ (excursion ..),excursion,he',← Real.exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (trip_nn ..) hw)
      (Real.one_le_exp_iff.mpr (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hr hq)))
  rw [zero_mul]
  exact mul_nonneg (mul_nonneg (trip_nn ..) (mul_nonneg hw (Real.exp_pos _).le)) (Real.exp_pos _).le

end AH.Census.Group.Heat.Motion
