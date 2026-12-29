module

public import Pairing.HazeApart
public import Pairing.HazeBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From conditional charges to geometric rarity in the original joint law -/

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

def view (x : Ω → M.plan.Out) (o : Ω) := M.plan.before (x o)

theorem conditional (h : M.plan.Samples μ x Z) (hz : 0 < Z)
    (A : M.plan.In → Finset C) (D : M.plan.In → Spot C → Prop)
    (hb : ∀ w s, D w s → s.1 < k)
    (hc : ∀ w c, c ∈ A w → ∃ i, D w (i,c))
    (hp : ∀ j r S, pack d S →
      (M.part j).toll r (fun t z => ∀ s ∈ S, D (M.inside j r t z) s) ≤
        (M.part j).norm r * Veil.fee a S) :
    Rare μ d (fun o => A (M.view x o)) a :=
  ⟨fun o => D (M.view x o),k,⟨fun _ => hb _,fun _ => hc _⟩,
    fun S hs => M.risk h hz (fun w => ∀ s ∈ S, D w s) (fun j r => hp j r S hs)⟩

theorem contacts (h : M.plan.Samples μ x Z) (hz : 0 < Z) (ha : 0 ≤ a)
    (hc : ∀ j, (M.part j).Contact d k a) :
    Rare μ d (fun o => M.second (M.view x o)) a :=
  M.conditional (k := k+1) h hz M.second (fun w s => s.1 = k ∧ s.2 ∈ M.second w)
    (fun _ _ he => Nat.lt_succ_of_le he.1.le) (fun _ _ he => ⟨k,rfl,he⟩)
    (fun j => (M.part j).paid (hc j) ha)

theorem flags (h : M.plan.Samples μ x Z) (hz : 0 < Z)
    (hf : ∀ j, (M.part j).FlagsAt d a) :
    Rare μ d (fun o => M.third (M.view x o)) a := by
  refine M.conditional (k := univ.sup (fun j => (hf j).last)) h hz M.third
    (fun w => (hf w.1.1).lit w.1.2.2.1) ?_
    (fun w => (hf w.1.1).witness w.2 w.1.2.2.1) (fun j => (hf j).paid)
  exact fun w _ he => ((hf w.1.1).bound he).trans_le
    (le_sup (f := fun j => (hf j).last) (mem_univ _))

end Mix
end AH.Fibre
