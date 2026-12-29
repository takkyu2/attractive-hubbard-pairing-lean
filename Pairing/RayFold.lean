module

public import Pairing.RayCone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Revealing the two halves together, with arbitrary dependence between the halves -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

def fold (w j : ℕ) := min j (w-j)

theorem both {F : ℕ → ℝ} (h : ∀ j ≤ w, 0 ≤ F j) :
    ∑ j ∈ range (w+1), F j ≤ ∑ j ∈ range (w/2+1), (F j + F (w-j)) := by
  have hh (j) (hj : j ∈ range (w+1)) : fold w j ∈ range (w/2+1) := by
    rw [mem_range,fold]
    omega
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hs : (range (w+1)).filter (fun u => fold w u = j) ⊆ {j,w-j} := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    simp only [mem_insert,mem_singleton]
    rw [mem_range] at hu
    unfold fold at he
    omega
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro i hi _
    simp only [mem_insert,mem_singleton] at hi
    exact h _ (by omega)
  by_cases he : j = w-j
  · have hh' : ({j,w-j} : Finset ℕ) = {j} := by rw [← he,insert_eq_of_mem (mem_singleton_self _)]
    rw [hh',sum_singleton]
    exact le_add_of_nonneg_right (h _ (by omega))
  rw [sum_pair he]

structure Film (Y : Sample w → ℕ → Cell n) : Prop where
  axis : ∀ o o' t, t ≤ w → Axial w t (Y o') (Y o t)
  past : ∀ {i b s t}, ∀ h : Block w i b s t, ∀ o x, ∀ j ≤ w, fold w j ≤ s →
    Y (h.write o x) j = Y o j
  spread : ∀ {i b s t}, ∀ h : Block w i b s t, ∀ o, ∀ j ≤ w, fold w j = t →
    Injective (fun x : Color i => Y (h.write o x) j)

def joint (Y : Sample w → ℕ → Cell n) (o' : Sample w) (t : ℕ) (o : Sample w) :=
  level w (Y o') (Y o t) + level w (Y o') (Y o (w-t))

variable {Y : Sample w → ℕ → Cell n}

theorem Film.test (h : Film Y) (o' : Sample w) : Test (joint Y o') (w/2) (2*budget) := by
  refine ⟨by omega,mul_nonneg (by norm_num) budget_nn,?_,?_,?_⟩
  · intro j hj o
    have h₁ := level_bound (h.axis o o' j (by omega))
    have h₂ := level_bound (h.axis o o' (w-j) (by omega))
    unfold joint; constructor <;> linarith
  · intro i b s t g ht o x j hj
    have hp : 0 < 16^i := by positivity
    have hs := g.start
    have hs' := g.stop
    rw [Nat.add_mul,one_mul] at hs'
    rw [joint,joint,h.past g o x j (by omega) (by unfold fold; omega),
      h.past g o x (w-j) (by omega) (by unfold fold; omega)]
  intro i b s t g ht o
  have he (j) (hj : j ≤ w) (hf : fold w j = t) :
      ∑ x : Color i, level w (Y o') (Y (g.write o x) j) ≤ budget :=
    many_levels (h.spread g o j hj hf) (fun _ => h.axis _ o' j hj)
  unfold joint
  rw [sum_add_distrib,two_mul]
  exact add_le_add (he t (by omega) (by unfold fold; omega))
    (he (w-t) (by omega) (by unfold fold; omega))

end AH.Cubic.RayPath
