module

public import Pairing.RayFloor
public import Pairing.BatchCheck
import Mathlib.Tactic.Ring

/-! # Binary choices on arbitrary rows, with residual fixed rows included -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable (g : I → Option E)

abbrev Fiber (g : I → Option E) (e : Option E) := {i // g i = e}
def N (g : I → Option E) (e : E) := Fintype.card (Fiber g (some e))
def idle (g : I → Option E) := Fintype.card (Fiber g none)
def row (e : E) := (Fintype.equivFin (Fiber g (some e))).symm
def vote (b : I → Bool) : Tie.Choices (N g) := fun e j => b (row g e j).val
def current (b : I → Bool) := Tie.flow (N g) (vote g b)

def separate : (I → Bool) ≃ ((Fiber g none → Bool) × Tie.Choices (N g)) :=
  ((Equiv.sigmaFiberEquiv g).symm.arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.piCurry (β := Fiber g) (fun _ _ => Bool)).trans
      ((Equiv.piOptionEquivProd (β := fun e => Fiber g e → Bool)).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight
          (fun e => (row g e).symm.arrowCongr (Equiv.refl Bool))))))

omit [Fintype Y] [Fintype C] in
theorem sum_votes (f : (E → ℤ) → ℝ) :
    ∑ b : I → Bool, f (current g b) =
      (2:ℝ)^idle g * ∑ t ∈ Tie.base (N g), Route.amount (N g) t * f t := by
  have he := Equiv.sum_comp (separate g)
    (fun z => f (Tie.flow (N g) z.2))
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,Tie.collect] at he
  exact he

omit [Fintype Y] [Fintype C] in
theorem group_sum {M : Type} [AddCommMonoid M] (F : I → M) :
    ∑ i, F i = (∑ i : Fiber g none, F i.val) + ∑ e, ∑ j : Fin (N g e), F (row g e j).val := by
  rw [← Fintype.sum_fiberwise g F,Fintype.sum_option]
  exact congrArg (_+·) (sum_congr rfl fun e _ =>
    (Equiv.sum_comp (row g e) (fun i => F i.val)).symm)

end AH.Label
