module

public import Pairing.Occupation
public import Pairing.Shell
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Undirected nearest-neighbour bonds, including odd periods -/

@[expose] public section
noncomputable section
open Classical Matrix Finset

namespace AH

abbrev Dir (I : Type) := I × Bool

variable {X I : Type} [AddCommGroup X] (δ : I → X)
def offset (j : Dir I) := if j.2 then -δ j.1 else δ j.1
def near (x : X) (j : Dir I) := x + offset δ j

structure Simple : Prop where
  nz : ∀ i, δ i ≠ 0
  inj : Function.Injective (offset δ)

theorem Simple.distinct (hs : Simple δ) (x : X) (j : Dir I) : near δ x j ≠ x := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [near,offset,hs.nz]

theorem Simple.unique (hs : Simple δ) (x : X) : Function.Injective (near δ x) :=
  fun _ _ h => hs.inj (add_left_cancel h)

theorem two_coord (n : ℕ) : (1 : Coord n) ≠ -1 := by
  intro h
  have he : (2 : Coord n) = 0 := by rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg.mpr h]
  have hv := congrArg ZMod.val he
  rw [show (2 : Coord n) = ((2:ℕ) : Coord n) by norm_num,ZMod.val_natCast_of_lt
    (show 2 < side n by unfold side; omega),ZMod.val_zero] at hv
  contradiction

theorem simple_by_coord {n : ℕ} (p : I → X → Coord n)
    (a : ∀ i j, p i (δ j) = if i = j then 1 else 0)
    (h : ∀ i x, p i (-x) = -p i x) (hz : ∀ i, p i 0 = 0) : Simple δ := by
  have hn : (1 : Coord n) ≠ 0 := by
    intro he
    exact two_coord n (by rw [he,neg_zero])
  constructor
  · intro i hi
    have e := a i i
    rw [hi,hz,ite_eq_left rfl] at e
    exact hn e.symm
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have e := congrArg (p i) he
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> first | rfl | simp only [offset,Bool.false_eq_true,↓reduceIte,h,a] at e
    · exact (two_coord n e).elim
    · exact (two_coord n e.symm).elim
  cases b <;> cases c <;> simp [offset,h,a,hij,hn] at e

theorem simple_square (n : ℕ) : Simple (square n) := by
  apply simple_by_coord _ (fun i x => if i then x.2 else x.1 : Bool → Plane n → Coord n)
  · intro i j; cases i <;> cases j <;> simp [square]
  · intro i x; cases i <;> rfl
  · intro i; cases i <;> rfl

theorem simple_cubic (n : ℕ) : Simple (cubic n) := by
  apply simple_by_coord _ (fun i x => x i : Fin 3 → Cube n → Coord n)
  · intro i j
    simp [cubic, Pi.single_apply]
  · exact fun _ _ => rfl
  · exact fun _ => rfl

def incoming : (X × Dir I) ≃ Arc X I where
  toFun := fun ⟨x,i,b⟩ => ((if b then x-δ i else x,i),!b)
  invFun := fun e => (dst δ e,e.1.2,!e.2)
  left_inv := by rintro ⟨x,i,b⟩; cases b <;> simp [dst]
  right_inv := by rintro ⟨⟨x,i⟩,b⟩; cases b <;> simp [dst]

variable [Fintype X] [Fintype I]

theorem sum_near {M : Type} [AddCommMonoid M] (f : X → X → M) :
    ∑ x, ∑ j : Dir I, f x (near δ x j) = ∑ a, f (dst δ a) (src δ a) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (incoming δ)
  rintro ⟨x,i,b⟩
  cases b <;> simp [near,offset,incoming,dst,src,sub_eq_add_neg]

theorem sum_near_rev {M : Type} [AddCommMonoid M] (f : X → X → M) :
    ∑ x, ∑ j : Dir I, f (near δ x j) x = ∑ x, ∑ j : Dir I, f x (near δ x j) := by
  rw [sum_near δ (fun u v => f v u),sum_near δ f]
  conv_rhs => rw [← sum_rev]
  simp only [dst_rev,src_rev]

theorem sum_near_twice {M : Type} [AddCommMonoid M] (f : X → X → M)
    (h : ∀ x y, f x y = f y x) :
    ∑ x, ∑ j : Dir I, f x (near δ x j) =
      (∑ x, ∑ i, f x (x+δ i)) + ∑ x, ∑ i, f x (x+δ i) := by
  rw [sum_near]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,dst,src,Bool.false_eq_true,
    ↓reduceIte,h (_+_) _,sum_add_distrib]

theorem dir_card (I : Type) [Fintype I] : Fintype.card (Dir I) = 2 * Fintype.card I := by
  simp [Dir,mul_comm]

end AH
