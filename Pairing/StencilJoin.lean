module

public import Pairing.Stencil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The accepted determinant formula in each of the three sectors -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock Veil Deck.Layout

variable {C J E σ : Type} [Fintype σ] [DecidableEq σ]
    {u v : E → C} {p : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ}

namespace Stencil

variable (Z : Stencil C J σ) (j : J)
local notation "L₀" => Stencil.L Z j
local notation "A₀" => Stencil.A Z j
local notation "M₀" => Stencil.M Z j
local notation "P₀" => Stencil.P Z j
local notation "B₀" => Stencil.album Z

variable {Z j} (ha : (Z.A j).Distinct) (hm : Socket.determined (Z.M j))
    (hs : Z.prepared j)
include ha hm hs

theorem paid (r : (L₀).Perm) (w : (L₀).I → Option Bool) (hw : singly w) (f : (L₀).Paths) :
    (B₀).price j * (P₀).paid r w f =
      if Z.passes j r w f then Z.scale j * ((A₀).links (line r w) univ).value
        (M₀ (line r w) f univ) else 0 := by
  change Z.scale j * Z.base j *
    (if (P₀).accepted (r,w,f) then (Frame.measured L₀ A₀ M₀).weight r w f else 0) = _
  rw [mul_assoc]
  by_cases ht : (P₀).accepted (r,w,f)
  · rw [ite_eq_left ht]
    have he := disintegrate (r := r) (f := f) (r₀ := Z.initial j) (f₀ := Z.paths j) ha hm hw
      (fun hi => hs _ _ hw _ ⟨ht,hi⟩)
    unfold base
    rw [he]
    simp only [passes,ht,true_and,mul_ite,mul_zero]
  simp only [passes,ht,false_and,ite_false,mul_zero]

theorem cost (r : (L₀).Perm) (f : (L₀).Paths) :
    (B₀).cost j r f =
      if Z.passes j r (shut _) f then Z.scale j * (M₀ (line r (shut _)) f univ).det^2 else 0 := by
  refine (paid ha hm hs r (shut _) (.inl rfl) f).trans ?_
  rw [Socket.closed]

theorem opened (i : (L₀).I) (z : Bool) (r : (L₀).Perm) (f : (L₀).Paths) :
    (B₀).price j * (P₀).paid r (cut i z) f =
      if Z.passes j r (cut i z) f then Z.scale j *
        (force (M₀ (line r (cut i z)) f univ) (fun _ : Fin 1 => (A₀).gain z)
          (fun _ => (A₀).loss z)).det^2 else 0 := by
  refine (paid ha hm hs r (cut i z) (.inr ⟨i,z,rfl⟩) f).trans ?_
  rw [Socket.opened]

end Stencil
end AH.Fibre.Lane
