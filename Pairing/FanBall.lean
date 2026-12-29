module

public import Pairing.FanDefect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Counting midpoint choices off all protected endpoints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {k l : ℕ}

omit [Fintype I] [NeZero L] in
theorem inBox.add (hx : inBox g D x) (hy : inBox g E y) :
    inBox g (D+E) (x+y) := by
  obtain ⟨i,rfl,hi⟩ := hx
  obtain ⟨j,rfl,hj⟩ := hy
  refine ⟨i+j,?_,fun k => ?_⟩
  · unfold project
    rw [← map_add]
    congr 1
    ext
    simp
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hi k) (hj k))

omit [Fintype I] [NeZero L] in
theorem inBox.mono (hx : inBox g D x) (h : D ≤ E) :
    inBox g E x := by
  obtain ⟨i,rfl,hi⟩ := hx
  exact ⟨i,rfl,fun j => (hi j).trans h⟩

omit [Fintype I] [NeZero L] in
theorem inBox.join (hx : inBox g D (x-y)) (hy : inBox g E (y-z))
    (h : D+E ≤ Z) : inBox g Z (x-z) := by
  simpa using (hx.add g hy).mono g h

theorem miles_inBox (hx : (mileage g x:ℝ) ≤ D) : inBox g D x := by
  obtain ⟨i,hi,hj⟩ := nearest_site g x
  refine ⟨i,hi,fun j => (hj j).le.trans ?_⟩
  exact le_trans (Nat.cast_le.mpr (single_le_sum
    (f := fun k => Spectral.dist (g.lay.symm x k)) (fun _ _ => Nat.zero_le _) (mem_univ j))) hx

def cube (k : ℕ) (z : X) : Finset X :=
  univ.image fun j : Nodes I k => z + project g (approx 1 j)

theorem node_bound (j : Fin (2*k+1)) : |((j.val:ℤ)-k:ℤ)| ≤ k := by
  rw [abs_le]; omega

omit [NeZero L] in
theorem mem_cube : x ∈ cube g k z ↔ inBox g k (x-z) := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    refine ⟨approx 1 j,by abel,fun i => ?_⟩
    rw [approx,Nat.cast_one,mul_one]
    exact_mod_cast node_bound (j i)
  rintro ⟨ξ,hξ,hh⟩
  have h (i) : |ξ i| ≤ k := by exact_mod_cast hh i
  let j : Nodes I k := fun i => ⟨(ξ i+k).toNat,by have := abs_le.mp (h i); omega⟩
  have he : approx 1 j = ξ := by
    funext i
    have := abs_le.mp (h i)
    simp only [j,approx,Nat.cast_one,mul_one]
    omega
  exact mem_image.mpr ⟨j,mem_univ _,by rw [he,hξ,add_sub_cancel]⟩

omit [NeZero L] in
theorem cube_le : (cube g k z).card ≤ (2*k+1)^d₁ :=
  card_image_le.trans_eq (by simp [Nodes])

omit [NeZero L] in
theorem cube_eq (hl : 2*k < L) : (cube g k z).card = (2*k+1)^d₁ := by
  suffices Function.Injective (fun j : Nodes I k => z + project g (approx 1 j)) by
    rw [cube,card_image_of_injective _ this]
    simp [Nodes]
  intro i j hij
  have he := congrArg g.lay.symm (add_left_cancel hij)
  simp only [project,g.lay.symm_apply_apply] at he
  funext b
  apply Fin.ext
  have hn : (approx 1 i b - approx 1 j b) = 0 := by
    apply short_int (L := L)
    · have ha := abs_le.mp (node_bound (i b))
      have hb := abs_le.mp (node_bound (j b))
      exact_mod_cast (show |approx 1 i b - approx 1 j b| < (L:ℤ) by
        simp only [approx,Nat.cast_one,mul_one,abs_lt]; omega)
    rw [Int.cast_sub,congrFun he b,sub_self]
  simp only [approx,Nat.cast_one,mul_one] at hn
  omega

def taboo (k : ℕ) (W : Finset X) := W.biUnion (cube g k)
variable {W : Finset X}

omit [NeZero L] in
theorem taboo_le : (taboo g k W).card ≤ W.card * (2*k+1)^d₁ :=
  (card_biUnion_le ..).trans ((sum_le_sum fun _ _ => cube_le g).trans_eq
    (by rw [sum_const,smul_eq_mul]))

theorem outside_taboo (h : x ∉ taboo g k W) (hy : y ∈ W) :
    (k:ℝ) < (mileage g (y-x):ℝ) := by
  rw [miles_comm]
  by_contra! he
  exact h (mem_biUnion.mpr ⟨y,hy,(mem_cube g).mpr (miles_inBox g he)⟩)

omit [NeZero L] in
theorem middle_le (hl : 2*l < L) :
    (2*l+1)^d₁ ≤ (cube g l z \ taboo g k W).card + W.card * (2*k+1)^d₁ := by
  have ha := card_le_card (show cube g l z ⊆ (cube g l z \ taboo g k W) ∪ taboo g k W by
    intro x hx; by_cases hy : x ∈ taboo g k W <;> simp [hx,hy])
  have hb := ha.trans (card_union_le ..)
  rw [cube_eq g hl] at hb
  exact hb.trans (Nat.add_le_add_left (taboo_le g) _)

end AH.Census.Group.Heat.Motion
