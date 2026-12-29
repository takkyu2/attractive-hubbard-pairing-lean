module

public import Pairing.OverlappingTests
public import Pairing.ContactCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # An observation label is a site with a diffuse time window -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Wick Records Wire Wire.Many Fiber

variable {X I Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n k : ℕ}
  {a b : ℝ} {x : Ω → X} {d : Ω → Ω → ℕ}

variable {S : Ω → Finset (Fin (side n))}

structure Layout (δ : I → X) (x : Ω → X) (d : Ω → Ω → ℕ)
    (S : Ω → Finset (Fin (side n))) (a U β b : ℝ) : Prop where
  size : ∀ z, (S z).card * (dt (side n)*a) ≤ 1
  cone : ∀ z, ∃ p : Node n X → ℝ,
    Smooth δ p (dt (side n)*β*U/4) (b^16) ∧
    (∀ t ∈ S z, p (zIndex n t,x z) ≤ 16*Real.log b) ∧
    ∀ w, ∀ t ∈ S w, 16*Real.log b * d w z - 16*Real.log b ≤ p (zIndex n t,x w)

def chooseTime {N : ℕ} (S : Ω → Finset (Fin N)) (a : ℝ) (v : Fin k → Ω) (j : Fin k)
    (u : Fin N) := if u ∈ S (v j) then dt N * a else 0

omit [Fintype X] [Fintype I] in
theorem Layout.diffuse (g : Layout δ x d S a U β b) (ha : 0 ≤ a) (v : Fin k → Ω) :
    Diffuse (chooseTime S a v) (dt (side n) * a) := by
  have hh : 0 ≤ dt (side n) := by unfold dt; positivity
  refine ⟨fun _ _ => ?_,fun j => ?_,fun _ _ => ?_⟩
  · unfold chooseTime; split <;> positivity
  · simp only [chooseTime,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact g.size _
  unfold chooseTime; split <;> first | exact le_rfl | positivity

theorem support {N : ℕ} {T : Ω → Finset (Fin N)} {v : Fin k → Ω} {s : Fin k → Fin N}
    (h : draw (chooseTime T a v) s ≠ 0) (j : Fin k) : s j ∈ T (v j) := by
  by_contra hn
  exact h (prod_eq_zero (mem_univ j) (by simp [chooseTime,hn]))

theorem read_size (v w : Fin k → Ω) (R : Record X (side n)) (ha : 0 ≤ a) (j l : Fin k) :
    Fiber.mass (reading δ t U μ β i (chooseTime S a v) (chooseTime S a w) (x ∘ v) (x ∘ w) R) j l =
      rect δ t U μ β i R a (S (v j)) (S (w l)) (x (v j)) (x (w l)) := by
  have hh : 0 ≤ dt (side n) * a := by unfold dt; positivity
  simp only [Fiber.mass,reading,chooseTime,Function.comp_apply,rect,Finset.mul_sum]
  rw [← sum_filter_of_ne (p := fun z => z ∈ S (v j)) (by
    intro s _ hn
    by_contra he
    exact hn (by simp [he])),filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter_of_ne (p := fun z => z ∈ S (w l)) (by
    intro u _ hn
    by_contra he
    exact hn (by simp [he])),filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun u hu => by
    rw [ite_eq_left hs,ite_eq_left hu,abs_mul,abs_of_nonneg hh,abs_mul,abs_of_nonneg hh,sq]
    ring

end AH.Sweep.Beacon
