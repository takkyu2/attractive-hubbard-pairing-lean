module

public import Pairing.SheetLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real trials with integer entries and two prescribed target predicates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

def stake (G : Dial (Bond n)) {P₀ : Stream n} (T : Trial P₀ bgt) (r : Ledger n) :=
  prize T (mask (readSet G.m G.h r.1 r.2.2)) * reward bgt

structure Test (P₀ : Stream n) (A₀ B₀ C₀ : Field n → Prop) where
  W : Stream n → ℝ
  rot : ∀ f, Period W (QXY.Dipole.rot n f)
  one : ∀ w, W (w+P₀) = W w+1
  origin : ∀ z, A₀ z → W (realFlow z) = 0
  plus : ∀ u v, A₀ u → ∀ f, realFlow v = realFlow u + via P₀ 1 f → B₀ v
  minus : ∀ u v, A₀ u → ∀ f, realFlow v = realFlow u + via P₀ (-1) f → C₀ v

theorem eval_pay (T : Trial w bgt) (K : Test w A₀ B₀ C₀) (hr : Ready G γ)
    (hi : IntegerFlow w) (hb : ∀ e, |w e| ≤ 2) :
    (∑' r, portion G A₀ r * stake G T r) ≤
      (∑' r, portion G B₀ r) + ∑' r, portion G C₀ r := by
  choose p hp using hi
  have hw : w = realFlow p := funext hp
  subst w
  have he : ∀ e, (p e).natAbs ≤ 2 := by
    intro e
    have ha := hb e
    rw [realFlow,← Int.cast_abs,abs_int] at ha
    exact_mod_cast ha
  refine pay_ledger T ⟨K.W,K.rot,K.one⟩ hr K.origin he ?_ ?_
  · intro u hu f
    apply K.plus _ _ hu (fun x => (f x:ℝ))
    rw [real_add,real_shift]
  intro u hu f
  apply K.minus _ _ hu (fun x => (f x:ℝ))
  rw [real_add,real_shift]

def atDemand (D : Site n → ℝ) (u : Field n) := demand u = D

theorem total_sector (hh : 0 < G.h) (D : Site n → ℝ) :
    HasSum (portion G (atDemand D))
      (∑ t ∈ Tie.base G.n, Tie.weight Prod.fst tip G.n D t) := by
  have ht := law (G := G) hh D (fun _ => 1)
  simp only [mul_one] at ht
  refine ht.congr_fun fun w => ?_
  by_cases he : demand (w.2.1+w.2.2) = D <;> simp [portion,atDemand,value,sector,bit,he]

end AH.Park
