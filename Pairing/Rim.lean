module

public import Pairing.SeedCost
public import Pairing.PairForm
import Mathlib.Tactic.Linarith

/-! # Both sides of the interface cancel exactly for a trial vanishing on the rim -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] {j : Y → X}
  (m : Move j) {C : Iso X Z}
  {v : Ket Y} {W : Op Y} (h : Start v W) (hc : Cleared j C)
local notation "L" => Tensor.left (Fock X) (Fock Z)
local notation "C'" => inject m W C

theorem fixed_edge (hj : Function.Injective j) (h : Start v W) (C : Iso X Z)
    {x z : X} (hx : x ∉ Set.range j) (hz : z ∉ Set.range j) :
    front (inject m W C) (pairEnergy x z) = front C (pairEnergy x z) := by
  have ht (a : X) (ha : a ∉ Set.range j) : Commute (b a)ᵀ (m.inner W) := by
    rw [b,transpose_mul]
    exact (m.exterior ha false W).2.mul_left (m.exterior ha true W).2
  have hb (a : X) (ha : a ∉ Set.range j) := outside (W := W) m ha
  have he : Commute (countBoth x z) (m.inner W) :=
    ((ht _ hx).mul_left (hb _ hx)).mul_left ((ht _ hz).mul_left (hb _ hz))
  apply stays m hj h
  rw [pairEnergy,pairGrad,transpose_sub]
  exact (((ht _ hx).sub_left (ht _ hz)).mul_left ((hb _ hx).sub_left (hb _ hz))).add_left
    (he.add_left he)

variable [AddCommGroup X] [AddCommGroup Y] {δ : I → X} {ε : I → Y}

structure Rim (δ : I → X) (ε : I → Y) (j : Y → X) (v : Ket Y) : Prop where
  inj : Function.Injective j
  right : ∀ y i, j y + δ i ≠ j (y+ε i) → b y * v = 0
  left : ∀ y i, j y - δ i ≠ j (y-ε i) → b y * v = 0

variable (r : Rim δ ε j v)
include h hc r
theorem unplanted {x : X} (i : I) (hx : x ∉ Set.range j) :
    front C' (pairEnergy x (x+δ i)) = front C (pairEnergy x (x+δ i)) := by
  by_cases hz : x+δ i ∈ Set.range j
  · obtain ⟨y,hy⟩ := hz
    have he : b y*v = 0 := r.left y i (by rw [hy,add_sub_cancel_right]; exact fun e => hx ⟨_,e.symm⟩)
    rw [← hy,energy_symm,rest (silent m r.inj h hc he),rest (hc y),fixed_site m r.inj h C hx]
  exact fixed_edge m r.inj h C hx hz

theorem dud (y : Y) (i : I) (hn : j y + δ i ≠ j (y+ε i)) :
    front C' (pairEnergy (j y) (j y+δ i)) = front C (pairEnergy (j y) (j y+δ i)) := by
  rw [rest (silent m r.inj h hc (r.right y i hn)),rest (hc y)]
  by_cases hz : j y + δ i ∈ Set.range j
  · obtain ⟨z,hz⟩ := hz
    have he : b z*v = 0 := by
      apply r.left z i
      rw [hz,add_sub_cancel_right]
      intro e
      apply hn
      exact hz.symm.trans (by rw [r.inj e,sub_add_cancel])
    rw [← hz,double_zero (silent m r.inj h hc he),double_zero (hc z)]
  exact fixed_site m r.inj h C hz

theorem link_bound (hs : Simple ε) {A : Op X} (ha : A.IsSymm) (β : ℝ)
    {u : Arc X I → ℝ} {a : X → ℝ} {ν : ℝ} [Fintype I] (hu : Mild ν u a) (hv : ν ≤ 1)
    (y : Y) (i : I) :
    rate u (j y,i) * (ev A β (front C' (pairEnergy (j y) (j y+δ i))) -
      ev A β (front C (pairEnergy (j y) (j y+δ i)))) ≤
      2 * bracket v (pairEnergy y (y+ε i)) * chance m C A β (vac Y) := by
  have he : y ≠ y+ε i := (show y+ε i ≠ y by simpa using hs.nz i).symm
  have hp := chance_nn m r.inj ha C β (vac Y)
  have hn := energy_nn v he
  by_cases hh : j y+δ i = j (y+ε i)
  · rw [hh,planted_link m r.inj h hc he,rest (hc y),double_zero (hc _),
      show ev A β 0 = 0 by simp [ev],sub_zero,ev_smul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu.top hv _) hn) hp
  rw [dud m h hc r _ _ hh,sub_self,mul_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hn) hp

end AH.Seed
