module

public import Pairing.GasIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separating the background and ordered contacts at finite mesh -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Sweep Wick.Clock Sweep.Panel Wire Function

namespace Field

variable {X I J C B ι : Type} [AddCommGroup X]
    {δ : I → X} {e : J ↪ X} {F : J → C} {c : C} {x y : X}
    {u v : Bits J} {ν τ : ℝ}

variable [Fintype I]

theorem bond_sum (hd : Simple δ) (x y : X) :
    ∑ a, pin y (near δ x a) = bond δ x y := by
  rw [bond_flip]
  by_cases he : nextTo δ y x
  · obtain ⟨a,ha⟩ := near_src he
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [bond,he,pin,ha]
    intro b _ hb
    exact ite_eq_right (fun hz => hb (hd.unique δ x (hz.trans ha.symm)))
  rw [bond,ite_eq_right he]
  apply sum_eq_zero
  intro a _
  apply ite_eq_right
  intro hz
  have h := bond_dir δ x a
  rw [hz,bond_flip,bond,ite_eq_right he] at h
  exact zero_ne_one h

def load (z : X → ℝ) (w : ι → X) (S : Finset ι) (x : X) :=
  z x + ∑ j ∈ S, pin (w j) x

def touch (δ : I → X) (x y : X) (τ : ℝ) := 2*τ*bond δ x y

omit [AddCommGroup X] [Fintype I] in
theorem load_insert (z : X → ℝ) (w : ι → X) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    load z w (insert i S) = fun y => load z w S y + pin (w i) y := by
  funext y
  rw [load,load,sum_insert hi]
  ring

theorem parts (hd : Simple δ) (z : X → ℝ) (w : ι → X) (S : Finset ι) :
    charge δ (load z w S) x τ = charge δ z x τ + ∑ j ∈ S, touch δ x (w j) τ := by
  rw [charge,charge]
  simp only [load,sum_add_distrib]
  rw [sum_comm (f := fun a j => pin (w j) (near δ x a))]
  simp only [bond_sum hd,mul_add,mul_sum,touch]

variable [Fintype J] {z : X → ℝ} {w : ι → X} {i : ι} {S : Finset ι}

theorem spread (hd : Simple δ) (hi : i ∉ S) (hx : Interior e δ F c (w i))
    (hr : Reads e F c u (load z w S)) (hs : Reads e F c v (load z w (insert i S))) :
    gas e δ F c v ν τ - gas e δ F c u ν τ =
      (ν-2*Fintype.card I)*τ - charge δ z (w i) τ - ∑ j ∈ S, touch δ (w i) (w j) τ := by
  rw [load_insert z w hi] at hs
  rw [increment hd hx hr hs,parts hd,sub_add_eq_sub_sub]

end Field
end AH.Census.Group
