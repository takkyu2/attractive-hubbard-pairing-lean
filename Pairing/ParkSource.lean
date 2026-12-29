module

public import Pairing.ParkUnique
public import QXY.UnitFlux
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The two winding sectors and every local source are invariant under repairs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

def demand (u : Field n) := Tie.div Prod.fst tip u

def crossings (n : ℕ) : Field n →+ (Bool → ℝ) where
  toFun u i := periodSum n i (realFlow u)
  map_zero' := by ext i; cases i <;> simp [periodSum,directed,flux,realFlow,QXY.Dipole.flip]
  map_add' u v := by
    ext i
    have hh : realFlow (u+v) = realFlow u + realFlow v := by ext; simp [realFlow]
    rw [hh,periodSum_add]
    rfl

theorem demand_at (u : Field n) (x : Site n) : demand u x = source x (realFlow u) := by
  have he (b : Bool) : ∑ y : Site n, (u (y,b):ℝ) *
      (Tie.point y x - Tie.point (tip (y,b)) x) =
      (u (x,b):ℝ) - u (x-step b,b) := by
    simp only [Tie.point,tip,eq_sub_iff_add_eq.symm,mul_sub,mul_ite,mul_one,mul_zero,
      sum_sub_distrib]
    simp
  simp only [demand,Tie.div,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  rw [he,he]
  simp only [source,LinearMap.coe_mk,AddHom.coe_mk,realFlow]
  ring

theorem convert_grad (g : Height n) :
    realFlow (grad n g) = rot n (fun x => (g x:ℝ)) := by
  funext e
  rw [realFlow,grad_at,Int.cast_sub,rot_at]

theorem grad_closed (g : Height n) : demand (grad n g) = 0 := by
  ext x
  rw [demand_at,convert_grad,rot_source]
  rfl

theorem grad_zero (g : Height n) : crossings n (grad n g) = 0 := by
  funext b
  change periodSum n b (realFlow (grad n g)) = 0
  rw [convert_grad,periodSum_rot]

theorem at_source (G : Dial (Bond n)) (D : Site n → ℝ) (f : (Bool → ℝ) → ℝ) :
    HasSum (fun r : Tie.Kit.Input (Bond n) => if demand (r.2.1+r.2.2) = D then
      (model G).entry G r * f (crossings n (r.2.1+r.2.2)) else 0)
    (∑ t ∈ Tie.base G.n, Tie.weight Prod.fst tip G.n D t * f (crossings n t)) := by
  refine (determined G).at_source Prod.fst tip D ?_ (crossings n) ?_ f
  · intro i x hx
    change accepts G i x at hx
    change demand (Tie.Kit.delta (taken i) x) = 0
    rw [hx.delta,grad_closed]
  intro i x hx
  change accepts G i x at hx
  change crossings n (Tie.Kit.delta (taken i) x) = 0
  rw [hx.delta,grad_zero]

end AH.Park
