module

public import Pairing.BinSample
public import Pairing.BernoulliSites
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Read the union clock of each pair of inspected sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census
open Records

variable {J : Type} [Fintype J] [DecidableEq J] {n m : ℕ}

def location (p : Mark (J × Bool)) : Option J := Option.map Prod.fst (Option.map Prod.fst p)

theorem single_pair (z : Fock (J × Bool)) (a u : ℝ) (c : Option J) :
    (∑ p, if location p = c then tick z a u p else 0) = Renewal.single (u*a) c := by
  have he := tick_sum z a u (fun p => if Option.map Prod.fst p = c then 1 else 0)
  simp only [ite_mul,zero_mul,one_mul] at he
  rw [show (fun p => if location p = c then tick z a u p else 0) =
    (fun p => if Option.map Prod.fst (Option.map Prod.fst p) = c then tick z a u p else 0) from rfl]
  rw [he,Fintype.sum_prod_type]
  cases c <;> simp [Renewal.single,Fintype.card_prod] <;> ring

variable (t : Fin m ↪ Coord n)
  (z : State (J × Bool) n)

theorem union_clocks {a : ℝ} (ha : 0 ≤ a) (f : (Fin m → Option J) → ℝ) :
    (∑ R, f (fun j => location (R (t j))) * clocks (bin t) a z R) =
    ∑ Y, f Y * ∏ i, Renewal.single (dt (side n)*a) (Y i) := by
  apply restricted t (fun i => weightAt (bin t) (z (i-1)) a (dt (side n)) i) location
  · intro i
    by_cases hi : i ∈ bin t
    · simp only [weightAt,hi,ite_true]
      exact tick_one _ ha (by unfold dt; positivity)
    simp [weightAt,hi]
  intro j c
  have hj : t j ∈ bin t := mem_image_of_mem _ (mem_univ _)
  simp only [weightAt,hj,ite_true]
  exact single_pair ..

def pattern (R : Tape n (J × Bool)) (j : J) : Renewal.Bits m :=
  fun i => Renewal.bitMap (location (R (t i))) j

theorem joint_reference {a : ℝ} (ha : 0 ≤ a) (F : J → Renewal.Bits m → ℝ)
    (hF : ∀ j y, 0 ≤ F j y) :
    (∑ R, (∏ j, F j (pattern t R j)) * clocks (bin t) a z R) ≤
    (Renewal.multiplier J (dt (side n)*a))^m * ∏ j, Renewal.E (Renewal.hit (dt (side n)*a)) (F j) := by
  exact le_trans (le_of_eq (union_clocks t z ha (fun Y =>
    ∏ j, F j (fun i => Renewal.bitMap (Y i) j))))
    (Renewal.independent _ (by unfold dt; positivity) F hF)

end AH.Census
