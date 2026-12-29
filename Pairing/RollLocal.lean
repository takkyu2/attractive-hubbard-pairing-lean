module

public import Pairing.RollLock
public import Pairing.RollCompare
import Mathlib.Tactic.Linarith

/-! # Local logarithmic comparisons on compatible configurations only -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}

namespace Graph
variable (G : Graph I A Ω E) [Fintype E]
    (l) (i : I) (t : I → A → Ω) (x : A → Ω)

variable {o : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
  {V : (I → A) → (I → Ω) → Finset I → ℝ}
  {z : I × I → Bool} {c : ℝ}

local notation "U₁" => V l (take l t)

def localTo (V : (I → A) → (I → Ω) → Finset I → ℝ) :=
  ∀ (l l' : I → A) (f f' : I → Ω) (S : Finset I), (∀ j ∈ S, l j = l' j ∧ f j = f' j) →
    V l f S = V l' f' S

def controlled (a : I × I → ℝ) (V : (I → A) → (I → Ω) → Finset I → ℝ)
    (l : I → A) := ∀ f, G.factor l f ≠ 0 → Bounded a (V l f)

omit [Fintype A] [Fintype Ω] [Fintype E] in
theorem same_cost {l' : I → A} (h : localTo V)
    (hs : ∀ i, frozen o d z i → l i = l' i) :
    prize o d a U₁ z = prize o d a (V l' (take l' t)) z := by
  apply preserve
  intro S hS
  apply h
  intro j hj
  have hj' := hs _ (hS j hj)
  exact ⟨hj',by simp only [take,hj']⟩

omit [Fintype A] [Fintype Ω] in
theorem compare (h : localTo V) (hc : G.controlled a V l) (ha : a (i,i) ≤ c)
    (f f' : I → Ω) (hf : G.factor l f ≠ 0) (hf' : G.factor l f' ≠ 0)
    (he : ∀ j, j ≠ i → f j = f' j) :
    Real.exp (V l f univ - V l f ∅) ≤
      Real.exp (2*c) * Real.exp (V l f' univ - V l f' ∅) := by
  have h₁ := (abs_le.mp ((hc f hf).single i (univ.erase i) (by simp))).2
  have h₂ := (abs_le.mp ((hc f' hf').single i (univ.erase i) (by simp))).1
  have he₁ := h l l f f' (univ.erase i) (fun j hj => ⟨rfl,he j (mem_erase.mp hj).1⟩)
  have he₂ := h l l f f' ∅ (by simp)
  rw [change,insert_erase (mem_univ _)] at h₁ h₂
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he₁,he₂,h₁,h₂,ha]

end Graph
end AH.Roll
