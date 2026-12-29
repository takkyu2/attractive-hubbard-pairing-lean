module

public import Pairing.ThinRare
public import Pairing.PlateSparse
public import Pairing.HazeLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose the preliminary cap at a fixed ratio to the required supply -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

open Plate Label

theorem larger_rates {η : ℝ} (hη : 0 < η) (D H : ℝ) (hh : 0 < H) :
    ∃ R : Rates η D, H ≤ R.H := by
  let b := min η (1/H)
  have hb : 0 < b := lt_min hη (by positivity)
  obtain ⟨R⟩ := Plate.choose hb D
  have hle : b ≤ η := min_le_left ..
  have he {z : ℝ} (hz : 0 < z) (y : ℝ) : Low.price η z y ≤ Low.price b z y := by
    rw [Low.price,Low.price,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hle hz.le]
  refine ⟨⟨R.h,R.R,R.b,R.B,R.H,R.hpos,R.Bpos,R.Hpos,R.gap,R.cap,R.budget,
    le_trans ?_ R.eligible,(he R.Hpos _).trans R.surplus,le_trans ?_ R.pins⟩,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (he R.Bpos _) (by norm_num)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (he R.Hpos _) (by norm_num)
  change H ≤ R.H
  have hc := R.pins
  rw [Low.price] at hc
  have hi := (le_div_iff₀ hh).mp (show b ≤ 1/H by exact min_le_right ..)
  apply le_of_mul_le_mul_left _ hb
  linarith only [hi,hc,Real.add_one_le_exp (0-b/2*R.H)]

def limit (κ H : ℝ) := ⌈(8*κ+2)*H⌉₊
def ratio (B k : ℕ) (κ : ℝ) := 2*((B*(2*k+1)^4:ℕ):ℝ)*(8*κ+3)

theorem limit_ratio (hk : 0 ≤ κ) (hh : 1 ≤ H) (B k : ℕ) :
    2*(Fibre.Deck.Layout.cap B k (limit κ H):ℝ) ≤ ratio B k κ * H := by
  have h₀ : 0 < H := zero_lt_one.trans_le hh
  have he : (limit κ H:ℝ) ≤ (8*κ+3)*H := by
    unfold limit
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (8*κ+2)*H),hh]
  rw [Fibre.Deck.Layout.cap,ratio,Nat.cast_mul,← mul_assoc,mul_assoc _ (8*κ+3)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem order {η : ℝ} (hη : 0 < η) (hq : 0 < q) (hk : 0 ≤ κ) (B k r : ℕ)
    (H₀ : ℝ) :
    ∃ R : Rates η (ratio B k κ), 1 ≤ R.H ∧ H₀ ≤ R.H ∧
      Real.exp (-R.H) ≤ (tighten (tighten q))^(r+1) ∧
      2*(Fibre.Deck.Layout.cap B k (limit κ R.H):ℝ) ≤ ratio B k κ * R.H := by
  have h : 0 < (tighten (tighten q))^(r+1) := by unfold tighten; positivity
  obtain ⟨R,hr⟩ := larger_rates hη (ratio B k κ)
    (max 1 (max H₀ (-Real.log ((tighten (tighten q))^(r+1))))) (by positivity)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  refine ⟨R,h₁,h₃,?_,limit_ratio hk h₁ B k⟩
  rw [← Real.le_log_iff_exp_le h]
  linarith only [h₄]

end AH.Thinning
