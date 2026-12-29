module

public import Pairing.HazeContact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for arbitrarily many separated failures by fixed-radius spots -/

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

theorem paid (h : M.Contact d k a) (ha : 0 ≤ a) (r : M.Perm)
    (S : Finset (Spot C)) (hs : pack d S) :
    M.toll r (fun t z => ∀ s ∈ S, M.knocked r t z k s) ≤ M.norm r * Veil.fee a S := by
  by_cases hh : ∀ s ∈ S, s.1 = k
  swap
  · have he (t z) : ¬ ∀ s ∈ S, M.knocked r t z k s :=
      fun e => hh fun s hs => (e s hs).1
    simp only [toll,event,fun t z => bit_false (he t z),mul_zero,sum_const_zero]
    exact mul_nonneg (M.norm_nn _) (fee_pos ha S)
  let U := fun i : ↥S => M.group i.val.2
  have hd : ∀ s t : ↥S, s ≠ t → ∀ i ∈ U s, ∀ j ∈ U t, ∀ e,
      M.g.incident i e → ¬M.g.incident j e := by
    intro s t hst i hi j hj e hei hej
    have ht := h.close i j _ _ e (M.mem_group.mp hi) (M.mem_group.mp hj) hei hej
    have he := hs _ s.property _ t.property (fun h => hst (Subtype.ext h))
    simp only [Veil.separate,Veil.rad,hh _ s.property,hh _ t.property] at he
    omega
  refine le_trans (M.sub r (B := fun t _ => ∀ s : ↥S, ∃ i ∈ U s, M.g.pinned i t) (fun t z he s => M.struck r t z s.val (he _ s.property))) ?_
  refine le_trans (M.clashes r U h.saf h.nn h.low h.width hd h.diag) ?_
  apply mul_le_mul_of_nonneg_left _ (M.norm_nn _)
  rw [Veil.fee,← prod_attach S (fun s => a^Veil.rad s)]
  have hδ := h.nn
  refine prod_le_prod₀ (fun i _ => by positivity) fun s _ => ?_
  rw [Veil.rad,hh _ s.property]
  exact h.cost _

end Deck
end AH.Fibre
