module

public import Pairing.RaySwing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite heat-kernel test for bounded exponential costs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

structure Test (f : ℕ → Sample w → ℝ) (m : ℕ) (c : ℝ) : Prop where
  length : m ≤ w
  cost : 0 ≤ c
  bounds : ∀ s ≤ m, ∀ o, 0 ≤ f s o ∧ f s o ≤ c
  past : ∀ {i b s t}, ∀ h : Block w i b s t, t ≤ m → ∀ o x, ∀ j ≤ s,
    f j (h.write o x) = f j o
  future : ∀ {i b s t}, ∀ h : Block w i b s t, t ≤ m → ∀ o,
    ∑ x : Color i, f t (h.write o x) ≤ c

variable {F : ℕ → Sample w → ℝ}

theorem Test.one (h : Test F m c) (hs : s ≤ m) (hj : s+j ≤ m)
    (V : Sample w → ℝ) (hp : ∀ o, 0 ≤ V o) (hv : Reads F s V) :
    fair (Sample w) (fun o => V o * F (s+j) o) ≤ kernel w j * (c * fair (Sample w) V) := by
  have hz := mul_nonneg h.cost ((fair _).nonneg hp)
  by_cases he : j = 0
  · subst j
    have hk : 1 ≤ kernel w 0 := by simpa using share (Nat.zero_le w) (j := 0) (by decide)
    refine le_trans ?_ (le_mul_of_one_le_left hz hk)
    rw [← Mean.scale]
    exact Mean.mono _ fun o => (mul_comm ..).trans_le
      (mul_le_mul_of_nonneg_right (h.bounds s hs o).2 (hp o))
  obtain ⟨i,b,g⟩ := align (show s < s+j by omega) (hj.trans h.length)
  refine (g.expectation hp (fun o x => hv _ _ (h.past g hj o x))
    (h.future g hj)).trans ?_
  exact mul_le_mul_of_nonneg_right (share g.scale (by simpa using g.comparable)) hz

theorem Test.forecast (h : Test F m c) : Forecast (fair (Sample w)) F m (64*c) := by
  intro s hs V hp hv
  refine (sum_le_sum (fun j hj => h.one hs (j := j)
    (by have := mem_range.mp hj; omega) V hp hv)).trans ?_
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_total ..) (mul_nonneg h.cost ((fair _).nonneg hp))

theorem Test.moment (h : Test F m c) (ha : 0 ≤ a) (hc : a*(64*c) ≤ 1/2) :
    fair (Sample w) (fun o => Real.exp (a*∑ j ∈ range (m+1), F j o)) ≤ 2 :=
  h.forecast.moment (fun s hs o => (h.bounds s hs o).1) ha hc

end AH.Cubic.RayPath
