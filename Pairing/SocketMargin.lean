module

public import Pairing.SocketStep
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From spatial exponential prices to the cellwise mixed-difference budget -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {q b y ε : ℝ} {D k : ℕ} {ρ : Z → Z → ℕ} {o : I → Z}
  {U : Finset I → ℝ}

def allowance (ρ : Z → Z → ℕ) (o : I → Z) (q : ℝ) (k : ℕ) (e : I × I) :=
  q^(ρ (o e.1) (o e.2) + k + 1)/2

structure Margin (q b y ε : ℝ) (D k : ℕ) : Prop where
  pos : 0 < q
  small : q ≤ 1
  decay : 1 ≤ b
  inside : 2*ε ≤ q^(D+k+1)/2
  outside : 1/y^800 ≤ q^(D+k+1)/2
  compare : 1/b ≤ q

variable (h : Margin q b y ε D k)
include h

theorem Margin.near (hl : ρ (o i) (o j) ≤ D) :
    2*ε ≤ allowance ρ o q k (i,j) := by
  refine h.inside.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact pow_le_pow_of_le_one h.pos.le h.small (by simp only; omega)

theorem Margin.far (hl : D < ρ (o i) (o j)) :
    1/y^800/b^(ρ (o i) (o j) - D) ≤ allowance ρ o q k (i,j) := by
  have hb := h.decay
  have hq := h.pos
  let d := ρ (o i) (o j) - D
  calc
    _ = 1/y^800*(1/b)^d := by rw [div_pow,one_pow,mul_one_div]
    _ ≤ q^(D+k+1)/2*q^d := mul_le_mul h.outside
      (pow_le_pow_left₀ (by positivity) h.compare _) (by positivity) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div,← pow_add]
      exact congrArg (fun n : ℕ => q^n/2) (show D+k+1+d = ρ (o i) (o j) + k + 1 by dsimp [d]; omega)

theorem Margin.bound (hr : Veil.Measure ρ)
    (h₁ : ∀ i ∈ T, ∀ S ⊆ T, i ∉ S → |Roll.change U i S| ≤ ε)
    (h₂ : ∀ i ∈ T, ∀ j ∈ T, ∀ S ⊆ T, i ≠ j → i ∉ S → j ∉ S →
      D < ρ (o i) (o j) →
      |Roll.change (Roll.change U i) j S| ≤ 1/y^800/b^(ρ (o i) (o j) - D)) :
    BoundedOn (allowance ρ o q k) U T := by
  refine ⟨fun e => by have := h.pos; unfold allowance; positivity,?_,?_⟩
  · intro i hi S hs hx
    have he := h₁ i hi S hs hx
    exact he.trans (le_trans (by linarith only [he,abs_nonneg (Roll.change U i S)])
      (h.near (by rw [hr.self]; exact Nat.zero_le _)))
  intro i hi j hj S hs hn hx hz
  rcases le_or_gt (ρ (o i) (o j)) D with he|he
  · have hi' : i ∉ insert j S := by simp [hn,hx]
    rw [Roll.change]
    exact (abs_sub ..).trans ((add_le_add
      (h₁ i hi (insert j S) (insert_subset hj hs) hi') (h₁ i hi S hs hx)).trans
        ((two_mul ε).symm.le.trans (h.near he)))
  exact (h₂ i hi j hj S hs hn hx hz he).trans (h.far he)

end Socket
end AH.Fibre.Lane
