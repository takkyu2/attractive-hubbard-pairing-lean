module

public import Pairing.DyadicMetric
public import Pairing.VeilPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compressed packing gives exactly the required planar witness intersections -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

open Risk QXY
variable {β : ℕ} {D : Ω → Spot (Site n) → Prop} {A : Ω → Finset (Site n)}
  {Q : List (Request n)} {x y : Request n}

theorem spacing (h : distant x y) : separate (metric dist) x y :=
  lt_of_not_ge fun e => h.not_ge ((le_iff.mp e).trans (balanced _ _))

theorem packed (hq : Q.Pairwise distant) : pack (metric dist) Q.toFinset := by
  induction Q with
  | nil => simp [pack]
  | cons a Q ih =>
    obtain ⟨ha,hq⟩ := List.pairwise_cons.mp hq
    rw [List.toFinset_cons]
    intro s hs t ht he
    rcases mem_insert.mp hs with rfl|hs' <;> rcases mem_insert.mp ht with rfl|ht'
    · exact False.elim (he rfl)
    · exact spacing (ha _ (List.mem_toFinset.mp ht'))
    · exact spacing (ha _ (List.mem_toFinset.mp hs')).symm
    exact ih hq _ hs' _ ht' he

theorem planar (h : Rare μ (metric dist) A ((2:ℝ)^β)⁻¹) : Thin μ β A := by
  obtain ⟨D,k,hc,hj⟩ := h
  refine ⟨D,k,⟨hc.bound,hc.covers⟩,fun Q hq => ?_⟩
  rw [← (list_zip (β := β) hq).2,show event D Q = seen D Q.toFinset from funext (for_list D Q)]
  exact hj _ (packed hq)

end Dyadic

end AH.Veil
