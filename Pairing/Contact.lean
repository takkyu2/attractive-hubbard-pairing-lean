module

public import Pairing.LaneReturn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The classical interval expression, before replacing clocks by their means -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

local notation "𝕃" => lane δ t U μ β T A
variable {s d : σ} {p q : Bool} {a b : Strip X I N}
  {l : Index X I} {u : Fin N}
  (h : Tiled (finePins I T) (lines δ t U μ β T) A)
  (ha : A s = .quiet a p) (hb : A d = .quiet b q)
  (hd : Simple δ)

def diagonalTime (I : Type) [Fintype I] (T : Record X N) :
    Placed (Depth N (width X I)) X → ℝ
  | .quiet a true => (track T a).card
  | _ => 0

def nextTo (δ : I → X) (a b : X) := ∃ e : Arc X I, a = src δ e ∧ b = dst δ e

def contact (δ : I → X) (T : Record X N) :
    Placed (Depth N (width X I)) X → Placed (Depth N (width X I)) X → ℝ
  | .quiet a false, .quiet b true =>
    if nextTo δ a.site b.site then ((track T a ∩ track T b).card : ℝ)^2 else 0
  | _, _ => 0

def mainCost [Fintype σ] (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) :=
  dt N * β * (μ+U/2) * ∑ s, diagonalTime I T (A s) +
    (dt N * β * t)^2 / 2 * ∑ s, ∑ d, contact δ T (A s) (A d)

local notation "fullAt" => (fun z => Piece.full (P z))
local notation "holdsAt" => stayBill (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt
local notation "backAt" => returns (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt

include h hd ha hb

theorem lane_charge (hy : a.site = tail δ l) (hx : b.site = head δ l) :
    ((𝕃 s d).card:ℝ) * (dt N * rate t (μ+U/2) β l)^2 =
      ((track T a ∩ track T b).card:ℝ) * (dt N * rate t (μ+U/2) β l)^2 := by
  have hh := lane_sum h ha hb hd hy hx (fun _ z => z^2) (by simp)
  have hc (i : E) (hi : i ∈ 𝕃 s d) : wt i ^ 2 = (dt N * rate t (μ+U/2) β l)^2 := by
    rw [cost_eq,lane_unique h ha hb hd hy hx hi]
  rw [sum_congr rfl hc,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  exact hh

omit hb in
theorem chemical_error (hu : |μ+U/2| ≤ t) :
    |holdsAt s - dt N * β * (μ+U/2) * diagonalTime I T (A s)| ≤
      ((𝕃 s s).card : ℝ) * ((dt N * β * t)^2 / 2) := by
  rw [stay_value h ha hd,ha]
  cases p
  · simp only [Bool.false_eq_true,ite_false,diagonalTime,mul_zero,sub_zero,abs_zero]
    positivity
  have hh := lane_charge h ha ha hd (l := .inr a.site) rfl rfl
  simp only [inter_self,rate,Sum.elim_inr,← mul_assoc] at hh
  simp only [diagonalTime,ite_true,bias]
  have he : (dt N * β * (μ+U/2))^2 ≤ (dt N * β * t)^2 := by
    rw [mul_pow,mul_pow (dt N * β) t]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact sq_le_sq.mpr (hu.trans (le_abs_self _))
  rw [show ((track T a).card:ℝ)*(dt N*β*(μ+U/2)-(dt N*β*(μ+U/2))^2/2) -
    dt N*β*(μ+U/2)*(track T a).card =
    -(((track T a).card:ℝ)*(dt N*β*(μ+U/2))^2/2) by ring,abs_neg,abs_of_nonneg (by positivity),
    ← hh,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num)) (by positivity)

theorem exchange_error :
    |backAt s d - (dt N * β * t)^2 / 2 * contact δ T (A s) (A d)| ≤
      ((𝕃 s d).card : ℝ) * ((dt N * β * t)^2 / 2) := by
  rw [ha,hb]
  by_cases hx : nextTo δ a.site b.site
  · obtain ⟨e,he,hf⟩ := hx
    rw [back_value h ha hb hd he hf]
    cases p <;> cases q <;> simp only [contact,ite_true,ite_false,Bool.false_eq_true,
      Bool.true_eq_false,and_false,false_and,true_and,mul_zero,sub_zero,abs_zero] <;> try positivity
    rw [ite_eq_left (show nextTo δ a.site b.site from ⟨e,he,hf⟩)]
    have hh := lane_charge h ha hb hd (l := .inl e) he hf
    simp only [rate,Sum.elim_inl,← mul_assoc] at hh
    rw [← mul_div_assoc,hh,show (dt N*β*t)^2/2*((track T a ∩ track T b).card:ℝ)^2 =
      (dt N*β*t*(track T a ∩ track T b).card)^2/2 by ring]
    exact count_pairs ..
  rw [no_return h ha hb hx]
  cases p <;> cases q <;> simp [contact,hx] <;> positivity

end AH.Sweep.Panel
