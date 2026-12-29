module

public import Pairing.FibreLoss

/-! # The edge capacity and the three sets covering the remaining shortages -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Mix
variable [Fintype J] (M : Mix u v p η J)

def sparse (A : ℝ) := ∀ j e,
  ((univ.filter fun i => (M.part j).G i (u e) ∨ (M.part j).G i (v e)).card : ℝ) ≤ A

omit [Fintype J] in
theorem capacity {A : ℝ} (h : M.sparse A) : M.plan.room A := by
  intro x e
  refine le_trans ?_ (h x.1 e)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.imp And.right And.right⟩

def first (H : ℝ) (o : M.plan.In) := (M.part o.1.1).poorly H o.2
def second (o : M.plan.In) := (M.part o.1.1).clash o.2 o.1.2
def third (o : M.plan.In) := (M.part o.1.1).stamp o.2 o.1.2.2.1

omit [Fintype J] in
theorem shortage (H : ℝ) (o : M.plan.In) :
    M.plan.need H o ⊆ M.first H o ∪ M.second o ∪ M.third o := by
  intro c hc
  exact (M.part o.1.1).lost o.2 o.1.2 (mem_filter.mp hc).2

end Mix
end AH.Fibre
