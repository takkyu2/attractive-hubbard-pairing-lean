module

public import Pairing.CubeFill
public import Pairing.RouteScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unnormalized finite measures and their subset costs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function Route

variable {Ω I Λ : Type} {Z : Ω → Finset I} {p : I → ℝ} {B : ℝ}

structure Mass (Ω : Type) where
  entries : Finset Ω
  wt : Ω → ℝ
  pos : ∀ o ∈ entries, 0 ≤ wt o

namespace Mass

variable (H : Mass Ω)

def sum (f : Ω → ℝ) := ∑ o ∈ H.entries, H.wt o * f o
def total := H.sum (fun _ => 1)
def buys (H : Mass Ω) (Z : Ω → Finset I) (B : ℝ) (p : I → ℝ) :=
  ∀ S, H.sum (fun o => bit (S ⊆ Z o)) ≤ B*∏ i ∈ S, p i

theorem sum_total : H.total = ∑ o ∈ H.entries, H.wt o := by simp [total,sum]

theorem nn : 0 ≤ H.total := by rw [sum_total]; exact sum_nonneg H.pos

theorem zero (h : H.total ≤ 0) (f : Ω → ℝ) : H.sum f = 0 := by
  rw [sum_total] at h
  exact sum_eq_zero fun o ho => mul_eq_zero_of_left
    (le_antisymm ((single_le_sum H.pos ho).trans h) (H.pos o ho)) _

theorem commute (μ : Mean Λ) (f : Λ → Ω → ℝ) :
    H.sum (fun o => μ (fun i => f i o)) = μ (fun i => H.sum (f i)) := by
  rw [sum]
  simp only [← Mean.scale]
  rw [← μ.total (fun o i => H.wt o * f i o)]
  rfl

def law (h : 0 < H.total) : Mean Ω where
  apply f := H.sum f / H.total
  const a := by
    rw [sum,← sum_mul,← sum_total,mul_div_cancel_left₀ _ h.ne']
  add f g := by simp only [sum,mul_add,sum_add_distrib,add_div]
  scale a f := by simp only [sum,mul_left_comm _ a,← mul_sum,mul_div_assoc]
  mono he := div_le_div_of_nonneg_right (sum_le_sum fun o ho =>
    mul_le_mul_of_nonneg_left (he o) (H.pos o ho)) h.le

theorem full (h : 0 < H.total) (f : Ω → ℝ) : H.total * H.law h f = H.sum f :=
  mul_div_cancel₀ _ h.ne'

variable {H}
theorem buys.grants (hb : H.buys Z B p) (h : 0 < H.total) (hp : 0 ≤ B) :
    Grants (H.law h) Z ((Real.sqrt (B/H.total))^2) p := by
  rw [Real.sq_sqrt (by positivity)]
  intro S
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hb S) h.le

end Mass
end AH.Cubic
