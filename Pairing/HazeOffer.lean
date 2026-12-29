module

public import Pairing.HazeTest
public import Pairing.FibreLive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sufficient conditions on the unlabelled exterior, menus and mixed differences -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Mix
variable (M : Mix u v p η J) {x : Ω → M.plan.Out}

def before (H : ℝ) (d : C → C → ℕ) (a : ℝ) :=
  ∃ (E : ∀ j, (M.part j).Perm → ((M.part j).I → (M.part j).X) → Spot C → Prop) (k : ℕ),
    (∀ j r f s, E j r f s → s.1 < k) ∧
    (∀ j r f c, c ∈ (M.part j).poorly H r → ∃ i, E j r f (i,c)) ∧
    (∀ S, pack d S →
      M.realSum (fun j r f => bit (∀ s ∈ S, E j r f s)) ≤ M.mass * Veil.fee a S)

theorem previous (h : M.plan.Samples μ x M.mass) (hz : 0 < M.mass)
    (hb : M.before H d a) :
    Rare μ d (fun o => M.first H (M.view x o)) a := by
  obtain ⟨D,k,hd,hc,hp⟩ := hb
  refine ⟨fun o => D (x o).1.1 (x o).2.1 (M.used (x o)),k,
    ⟨fun _ => hd _ _ _, fun _ => hc _ _ _⟩,?_⟩
  intro S hs
  apply le_of_mul_le_mul_left _ hz
  exact (M.restore h (fun j r f => bit (∀ s ∈ S, D j r f s))).le.trans (hp S hs)

theorem supply (h : M.plan.Samples μ x M.mass) (hz : 0 < M.mass) (ha : 0 ≤ a)
    (hb : M.before H d (tighten (tighten a)))
    (hc : ∀ j, (M.part j).Contact d k (tighten (tighten a)))
    (hf : ∀ j, (M.part j).FlagsAt d (tighten a)) :
    Rare μ d (fun o => M.plan.need H (M.view x o)) a := by
  have ht : 0 ≤ tighten a := sq_nonneg _
  have hp := (M.previous h hz hb).union (M.contacts h hz (sq_nonneg _) hc) ht
  exact (hp.union (M.flags h hz hf) ha).down fun o => M.shortage H _

end Mix
end AH.Fibre
