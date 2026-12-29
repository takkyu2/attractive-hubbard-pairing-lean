module

public import Pairing.HazeLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting target choices and contact neighborhoods without a volume factor -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

namespace Layout
variable {M} (L : M.Layout d k) {N b : ℕ}

def active (M : Deck u v p η) (i : M.I) := univ.filter fun y : Pick M.Y => M.K i y.y y.s ≠ 0

structure Links (L : M.Layout d k) : Prop where
  once : Injective fun e => (M.g.left e,M.g.right e)
  close : ∀ e, d (L.origin (M.g.left e)) (L.origin (M.g.right e)) ≤ k
  short : ∀ i y s, M.K i y s ≠ 0 → d (M.d y) (L.origin i) ≤ k
  choices : ∀ e, M.g.menu e ⊆ active M (M.g.left e) ×ˢ active M (M.g.right e)

def owned (M : Deck u v p η) (N : ℕ) := ∀ c, (univ.filter fun y => M.d y = c).card ≤ N

omit [Fintype C] in
theorem active_mem {i : M.I} {y : Pick M.Y} :
    y ∈ active M i ↔ M.K i y.y y.s ≠ 0 := by simp [active]

theorem choices (hg : Growth d b) (hn : owned M N) (hl : L.Links) (i : M.I) :
    (active M i).card ≤ cap b k N * 3 := by
  let U := univ.filter fun y => d (M.d y) (L.origin i) ≤ k
  refine (card_le_card_of_injOn (fun y : Pick M.Y => (y.y,y.s))
    (t := U ×ˢ (univ : Finset (Option Bool))) ?_ ?_).trans ?_
  · intro y hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl.short _ _ _ (active_mem.mp hy)⟩,mem_univ _⟩
  · rintro ⟨y,s⟩ _ ⟨y',s'⟩ _ he
    simp only [Prod.mk.injEq] at he
    exact congrArg₂ Pick.mk he.1 he.2
  rw [card_product,card_univ,Fintype.card_option,Fintype.card_bool]
  exact Nat.mul_le_mul_right _ (people hg M.d hn (L.origin i) k)

end Layout
end Deck
end AH.Fibre
