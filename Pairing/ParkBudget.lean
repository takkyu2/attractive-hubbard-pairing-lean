module

public import Pairing.ParkSmall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single choice of parameters for all side lengths and capacities -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

variable {γ q : ℝ}

open Filter
variable {ζ b δ : ℝ}

theorem eventually_fuel (M : ℕ) (hz : 0 < ζ) (b δ γ : ℝ) :
    ∀ᶠ h : ℕ in atTop, 4*(max (Tie.cost (M*h) δ ζ b) 0+2)+γ+1 ≤
      ζ/4*((h:ℝ)^2/4) := by
  let L := 4 * ((M:ℝ)*b+M)
  let C := 4*(b^2/(2*ζ)-Real.log (1-Real.exp (-δ))+Real.log (Tie.volume ζ)+2)+γ+1
  have aux (a c : ℝ) : ∀ᶠ h : ℕ in atTop, a*(h:ℝ)+c ≤ ζ/4*((h:ℝ)^2/4) := by
    have hh : ∀ᶠ h : ℕ in atTop, (a+|c|)*16/ζ ≤ (h:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hh,eventually_ge_atTop 1] with h he hk
    rw [div_le_iff₀ hz] at he
    have hs : (1:ℝ) ≤ h := by exact_mod_cast hk
    have h₁ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) h)
    linarith [le_abs_self c,le_mul_of_one_le_right (abs_nonneg c) hs]
  filter_upwards [aux L C,aux 0 (8+γ+1)] with h hh h₀
  rcases max_choice (Tie.cost (M*h) δ ζ b) 0 with he|he
  · rw [he,Tie.cost,Tie.expense,Nat.cast_mul]
    unfold L C at hh
    linarith
  rw [he]
  linarith

theorem eventually_window (m : ℕ) (hd : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, Tie.Window m R δ := by
  have hh : ∀ᶠ R : ℕ in atTop, 2*(m:ℝ)^2/δ ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop 1] with R he hr
  rw [div_le_iff₀ hd,mul_comm (R:ℝ)] at he
  exact ⟨hr,he,hd⟩

theorem global_budget (M : ℕ) (hz : 0 < ζ) (hd : 0 < δ) (b : ℝ)
    (hg : 0 ≤ γ) (hg' : 1296 * Real.exp (-γ) ≤ 1/16) :
    1 ≤ M → ∀ᶠ h : ℕ in atTop, ∀ᶠ R : ℕ in atTop,
    ∀ n (N : Bond n → ℕ), (∀ e, (N e:ℝ) ≤ Real.exp b*R) →
    ∃ G : Dial (Bond n), G.n = N ∧ G.h = h ∧ G.m = M*h ∧ G.R = R ∧
      G.δ = δ ∧ G.ζ = ζ ∧ G.b = b ∧ 0 < G.h ∧ enough G γ := by
  intro hM
  filter_upwards [eventually_fuel M hz b δ γ,eventually_ge_atTop 1] with h hh h₁
  filter_upwards [eventually_window (M*h) hd] with R hR
  intro n N hN
  have hm : h ≤ M*h := by simpa using Nat.mul_le_mul_right h hM
  exact ⟨⟨N,h,M*h,R,δ,ζ,b,hR,hm,hz,hN⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h₁,hg,hg',hh⟩

end AH.Park
