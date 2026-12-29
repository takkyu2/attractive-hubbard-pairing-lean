module

public import Pairing.RollPin
import Mathlib.Tactic.Linarith

/-! # Checking one interaction at a time, with no independence required between clashes -/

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

def Safe (r : I → A → Ω → ℝ) (q : ℝ) :=
  ∀ e a b, (a,b) ∈ G.menu e →
    (∀ y, ∑ x, (if G.fee e a b x y ≠ 1 then r (G.left e) a x else 0) ≤ q) ∧
    (∀ x, ∑ y, (if G.fee e a b x y ≠ 1 then r (G.right e) b y else 0) ≤ q)

omit [Fintype I] [Fintype E] in
theorem single (hr : ∀ i, Dice (r i)) (h : G.Safe r q)
    {e : E} {p : A × A} (he : G.incident i e) (hp : p ∈ G.menu e) :
    mean (r i) (fun y => if G.clashes (update t i y) e p then 1 else 0) ≤ q := by
  rcases p with ⟨a,b⟩
  obtain ⟨hl,hu⟩ := h e a b hp
  rcases he with rfl|rfl
  · have hh := (hr (G.left e)).at_one a
      (fun x => if G.fee e a b x (t (G.right e) b) ≠ 1 then 1 else 0)
    simp only [mul_ite,mul_zero,mul_one] at hh
    simpa only [clashes,update_self,update_of_ne (G.distinct e).symm] using
      hh.trans_le (hl _)
  have hh := (hr (G.right e)).at_one b
    (fun y => if G.fee e a b (t (G.left e) a) y ≠ 1 then 1 else 0)
  simp only [mul_ite,mul_zero,mul_one] at hh
  simpa only [clashes,update_self,update_of_ne (G.distinct e)] using
    hh.trans_le (hu _)

def width (i : I) := ∑ e ∈ univ.filter (G.incident i), (G.menu e).card

end Graph
end AH.Roll
