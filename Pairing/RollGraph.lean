module

public import Pairing.RollRows
public import Pairing.RollRare
import Mathlib.Tactic.Positivity

/-! # A table whose conflicts freeze only the two names incident to each affected edge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}
local notation "𝓟" => (fun i => law (r i))
local notation "p₀" => (fun i => r i (l i))

structure Graph (I A Ω E : Type) where
  left : E → I
  right : E → I
  distinct : ∀ e, left e ≠ right e
  menu : E → Finset (A × A)
  fee : E → A → A → Ω → Ω → ℝ
  range : ∀ e a b x y, fee e a b x y ∈ Set.Icc (0:ℝ) 1
  full : ∀ e a b x y, (a,b) ∉ menu e → fee e a b x y = 1

namespace Graph
variable (G : Graph I A Ω E)
def incident (i : I) (e : E) := G.left e = i ∨ G.right e = i
def value (l : I → A) (f : I → Ω) (e : E) :=
  G.fee e (l (G.left e)) (l (G.right e)) (f (G.left e)) (f (G.right e))

def clashes (t : I → A → Ω) (e : E) (p : A × A) :=
  G.fee e p.1 p.2 (t (G.left e) p.1) (t (G.right e) p.2) ≠ 1
def marked (t : I → A → Ω) (e : E) := ∃ p ∈ G.menu e, G.clashes t e p
def pinned (i : I) (t : I → A → Ω) := ∃ e, G.incident i e ∧ G.marked t e

variable [Fintype E]
def factor (l : I → A) (f : I → Ω) := ∏ e, G.value l f e
def score (l : I → A) (t : I → A → Ω) := G.factor l (take l t)
def outer (i : I) (l : I → A) (t : I → A → Ω) :=
  ∏ e ∈ univ.filter (fun e => ¬G.incident i e), G.value l (take l t) e

variable (l) (t : I → A → Ω)
omit [Fintype I] [Fintype A] [Fintype Ω] [Fintype E] in
theorem mark_of_value {e : E} (h : G.value l (take l t) e ≠ 1) : G.marked t e :=
  ⟨(l (G.left e),l (G.right e)),Classical.byContradiction fun h' => h (G.full _ _ _ _ _ h'),h⟩

omit [Fintype I] [Fintype A] [Fintype Ω] in
theorem score_eq {l' : I → A} (h : ∀ i, G.pinned i t → l i = l' i) :
    G.score l t = G.score l' t := by
  refine prod_congr rfl fun e _ => ?_
  by_cases hm : G.marked t e
  · have hl := h (G.left e) ⟨e,.inl rfl,hm⟩
    have hr := h (G.right e) ⟨e,.inr rfl,hm⟩
    simp only [value,take,hl,hr]
  exact (not_ne_iff.mp (mt (G.mark_of_value l t) hm)).trans
    (not_ne_iff.mp (mt (G.mark_of_value l' t) hm)).symm

theorem expansion (K : I → A → ℝ) (hr : ∀ i, Dice (r i)) :
    mean p₀ (G.factor l) * (∏ i, K i (l i)) =
      ∑ u, law 𝓟 u * G.score l u * (∏ i, K i (l i)) := by
  rw [← look l hr,mean,sum_mul]
  rfl

end Graph
end AH.Roll
