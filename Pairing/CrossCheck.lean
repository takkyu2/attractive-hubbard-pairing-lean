module

public import Pairing.ConeMin
public import Pairing.Trigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Sufficient separation for simultaneous rectangular tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Wick Records Wire Wire.Many Fiber

variable {X I Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n k : ℕ}
  {a b : ℝ} {x : Ω → X} {d : Ω → Ω → ℕ}

variable {S : Ω → Finset (Fin (side n))} {v w : Fin k → Ω}

structure Apart [Fintype Ω] (d : Ω → Ω → ℕ) (v w : Fin k → Ω) : Prop where
  injective : Function.Injective w
  separated : ∀ j l, l ≠ j → 4*d (v j) (w j)+4 ≤ d (v j) (w l)
  shell : ∀ j, ∑ z, (1/2:ℝ)^d (v j) z ≤ 256

def CrossCheck (δ : I → X) (t U μ β : ℝ) (i : I) (a b : ℝ)
    (S : Ω → Finset (Fin (side n))) (x : Ω → X) (d : Ω → Ω → ℕ)
    (v w : Fin k → Ω) (R : Record X (side n)) :=
  (∀ j, 2*budget b (d (v j) (w j)) ≤
    rect δ t U μ β i R a (S (v j)) (S (w j)) (x (v j)) (x (w j))) ∧
  ∀ j l, l ≠ j → rect δ t U μ β i R a (S (v j)) (S (w l)) (x (v j)) (x (w l)) ≤
    4*budget b (d (v j) (w l))

variable [Fintype Ω]

theorem Apart.nearest (g : Apart d v w) (j l : Fin k) : d (v j) (w j) ≤ d (v j) (w l) := by
  by_cases h : l = j
  · subst l; exact le_rfl
  have := g.separated j l h
  omega

theorem Apart.payoff (g : Apart d v w) (hb : 1024 ≤ b) (j : Fin k) :
    ∑ l ∈ univ.erase j, 4*budget b (d (v j) (w l)) ≤ budget b (d (v j) (w j)) := by
  have hp : 0 < b := by linarith
  let B := budget b (d (v j) (w j))
  have hB : 0 < B := budget_pos hp _
  have hh : (∑ l ∈ univ.erase j, (1/2:ℝ)^d (v j) (w l)) ≤ 256 := by
    rw [← sum_image (f := fun z => (1/2:ℝ)^d (v j) z) g.injective.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by positivity)).trans (g.shell j)
  calc
    _ ≤ ∑ l ∈ univ.erase j, (4*B/b) * (1/2:ℝ)^d (v j) (w l) := by
      apply sum_le_sum
      intro l hl
      have h₀ := Beacon.separated (by linarith : 256 ≤ b) (g.separated j l (mem_erase.mp hl).1)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀
        (by positivity : 0 ≤ b^40)) (by norm_num : (0:ℝ)≤4)).trans_eq
        (by unfold B budget; ring)
    _ ≤ (4*B/b) * 256 := by rw [← Finset.mul_sum]; gcongr
    _ ≤ B := by rw [div_mul_eq_mul_div,div_le_iff₀ hp]; nlinarith only [hB,hb]

theorem reserve (g : Apart d v w) (ha : 0 ≤ a) (hb : 1024 ≤ b) {R : Record X (side n)}
    (h : CrossCheck δ t U μ β i a b S x d v w R) :
    Reserve (reading δ t U μ β i (chooseTime S a v) (chooseTime S a w) (x ∘ v) (x ∘ w) R)
      (fun j => budget b (d (v j) (w j))) := by
  constructor
  · intro j
    simp_rw [read_size _ _ _ ha]
    exact (sum_le_sum fun l hl => h.2 j l (mem_erase.mp hl).1).trans (g.payoff hb j)
  intro j
  rw [read_size _ _ _ ha]
  exact h.1 j

end AH.Sweep.Beacon
