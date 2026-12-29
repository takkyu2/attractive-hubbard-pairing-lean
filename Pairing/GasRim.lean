module

public import Pairing.IncomingCost
public import Pairing.Binned
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A complete nearest-neighbour shell in the observed patch -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Sweep Wick.Clock Sweep.Panel Wire Function

namespace Field

variable {X I J C B ι : Type} [AddCommGroup X]
    {δ : I → X} {e : J ↪ X} {F : J → C} {c : C} {x y : X}
    {u v : Bits J} {ν τ : ℝ}

def Present (e : J ↪ X) (F : J → C) (c : C) (x : X) :=
  ∃ j, F j = c ∧ e j = x

def Interior (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (x : X) :=
  Present e F c x ∧ ∀ a, Present e F c (near δ x a)

def bond (δ : I → X) (x y : X) : ℝ := if nextTo δ x y then 1 else 0

theorem bond_flip (δ : I → X) (x y : X) : bond δ x y = bond δ y x := by
  have h (a b : X) : nextTo δ a b → nextTo δ b a := by
    rintro ⟨j,rfl,rfl⟩
    exact ⟨rev j,(src_rev ..).symm,(dst_rev ..).symm⟩
  simp only [bond,show nextTo δ x y ↔ nextTo δ y x from ⟨h x y,h y x⟩]

theorem bond_self (hd : Simple δ) (x : X) : bond δ x x = 0 := by
  apply ite_eq_right
  intro hh
  obtain ⟨a,ha⟩ := near_src hh
  exact hd.distinct δ x a ha

theorem bond_dir (δ : I → X) (x : X) (a : Dir I) : bond δ x (near δ x a) = 1 := by
  apply ite_eq_left
  rcases a with ⟨i,b⟩
  cases b
  · exact ⟨((x,i),false),rfl,rfl⟩
  exact ⟨((x-δ i,i),true),by simp [src],by simp [dst,near,offset,sub_eq_add_neg]⟩

variable [Fintype J]
omit [AddCommGroup X] in
theorem Present.pick (hx : Present e F c x) (f : X → ℝ) :
    (∑ j ∈ sites F c, pin x (e j) * f (e j)) = f x := by
  obtain ⟨j,hj,rfl⟩ := hx
  rw [sum_eq_single_of_mem j (show j ∈ sites F c by simp [sites,hj])]
  · simp [pin]
  intro k _ hk
  simp [pin,show e k ≠ e j from fun he => hk (e.injective he)]

variable [Fintype I]

theorem Interior.shell (hd : Simple δ) (hx : Interior e δ F c x) (f : X → ℝ) :
    ∑ j ∈ sites F c, bond δ x (e j) * f (e j) = ∑ a, f (near δ x a) := by
  have h (j : J) : bond δ x (e j) = ∑ a, pin (near δ x a) (e j) := by
    rw [bond_flip]
    by_cases he : nextTo δ (e j) x
    · obtain ⟨a,ha⟩ := near_src he
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp [bond,he,pin,ha]
      intro b _ hb
      exact ite_eq_right (fun hz => hb (hd.unique δ x (hz.symm.trans ha.symm)))
    rw [bond,ite_eq_right he]
    symm
    apply sum_eq_zero
    intro a _
    apply ite_eq_right
    intro hz
    apply he
    rw [hz]
    rcases a with ⟨i,b⟩
    cases b
    · exact ⟨((x,i),true),rfl,rfl⟩
    exact ⟨((x-δ i,i),false),by simp [src,near,offset,sub_eq_add_neg],by simp [dst]⟩
  simp only [h,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (hx.2 a).pick f

end Field
end AH.Census.Group
