module

public import Pairing.Modes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Translation invariance without a preferred ordering of modes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace AH

variable {X I : Type} [Fintype X]

structure OrthMap (X : Type) [Fintype X] where
  act : Op X →ₐ[ℝ] Op X
  transp : ∀ A, act Aᵀ = (act A)ᵀ
  trace : ∀ A, (act A).trace = A.trace

def orth (S : Op X) (hS : Sᵀ * S = 1) (hT : S*Sᵀ = 1) : OrthMap X where
  act := {
    toFun := fun B => S*B*Sᵀ
    map_zero' := by simp
    map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
    map_one' := by rw [mul_one, hT]
    map_mul' := fun A B => by
      simp only [mul_assoc]
      rw [← mul_assoc Sᵀ S, hS, one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,Matrix.smul_mul,hT] }
  transp := fun A => by
    change S*Aᵀ*Sᵀ = (S*A*Sᵀ)ᵀ
    rw [transpose_mul,transpose_mul,transpose_transpose,mul_assoc]
  trace := fun A => by
    change (S*A*Sᵀ).trace = A.trace
    rw [trace_mul_cycle,hS,one_mul]

theorem OrthMap.exp (p : OrthMap X) (A : Op X) : p.act (exp A) = exp (p.act A) :=
  map_exp p.act p.act.toLinearMap.continuous_of_finiteDimensional A

theorem orth_modes (p : Equiv.Perm X) (q : Equiv.Perm Bool) :
    ∃ u : OrthMap X, ∀ s x, u.act (c s x) = c (q s) (p x) := by
  obtain ⟨S,hS,hT,h⟩ := permute_modes (p.prodCongr q)
  exact ⟨orth S hS hT,fun s x => h (x,s)⟩

variable [AddCommGroup X]

theorem orth_shift (z : X) :
    ∃ u : OrthMap X, ∀ s x, u.act (c s x) = c s (z+x) :=
  orth_modes (Equiv.addLeft z) (Equiv.refl _)

variable {u : OrthMap X} {z : X} (hu : ∀ s x, u.act (c s x) = c s (z+x))
include hu

theorem translate_num (s : Bool) (x : X) : u.act (num s x) = num s (z+x) := by
  rw [num, map_mul, u.transp, hu]; rfl

theorem translate_N : u.act (N X) = N X := by
  rw [N, map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ ?_
  intro x
  rw [map_add,translate_num hu,translate_num hu]; rfl

theorem translate_double : u.act (double X) = double X := by
  rw [double, map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ ?_
  intro x
  rw [map_mul,translate_num hu,translate_num hu]; rfl

theorem translate_hop (s : Bool) (x y : X) :
    u.act (hop s x y) = hop s (z+x) (z+y) := by
  rw [hop,map_mul,u.transp,hu,hu]; rfl

theorem translate_b (x : X) : u.act (b x) = b (z+x) := by
  rw [b,map_mul,hu,hu]; rfl

theorem translate_pair (x y : X) : u.act (pair x y) = pair (z+x) (z+y) := by
  rw [pair,map_mul,u.transp,translate_b hu,translate_b hu]; rfl

theorem translate_mismatch (x : X) : u.act (mismatch x) = mismatch (z+x) := by
  simp only [mismatch,sing,map_add,map_mul,map_sub,map_one,translate_num hu]

variable [Fintype I] (δ : I → X) (t U μ β : ℝ)

theorem translate_kinetic : u.act (kinetic δ) = kinetic δ := by
  rw [kinetic, map_sum]
  refine Fintype.sum_equiv (((Equiv.addLeft z).prodCongr (Equiv.refl I)).prodCongr
    (Equiv.refl Bool)) _ _ ?_
  rintro ⟨⟨x,i⟩,r⟩
  rw [map_add,translate_hop hu,translate_hop hu]
  cases r <;> simp only [src,dst,↓reduceIte,Bool.false_eq_true,← add_assoc] <;> rfl

theorem translate_H : u.act (H δ t U μ) = H δ t U μ := by
  simp only [H,map_sub,map_smul,translate_kinetic hu,translate_N hu,translate_double hu]

omit hu in
theorem OrthMap.invariant (p : OrthMap X) (h : p.act (H δ t U μ) = H δ t U μ) (B : Op X) :
    avg δ t U μ β (p.act B) = avg δ t U μ β B := by
  have e : p.act (heat δ t U μ β) = heat δ t U μ β := by rw [heat,p.exp,map_smul,h]
  rw [avg,avg,← p.trace (heat δ t U μ β * B),map_mul,e]

omit hu in
theorem G_shift (z x y : X) : G δ t U μ β (z+x) (z+y) = G δ t U μ β x y := by
  obtain ⟨p,hp⟩ := orth_shift z
  rw [G,← translate_pair hp]
  exact p.invariant δ t U μ β (translate_H hp δ t U μ) _

omit hu in
theorem G_origin (x y : X) : G δ t U μ β x y = G δ t U μ β 0 (y-x) := by
  rw [← G_shift δ t U μ β x 0 (y-x),add_zero,add_sub_cancel]

omit hu in
theorem local_density (x : X) :
    density δ t U μ β = avg δ t U μ β (num false x + num true x) := by
  have he (y : X) :
      avg δ t U μ β (num false y + num true y) =
      avg δ t U μ β (num false x + num true x) := by
    obtain ⟨p,hp⟩ := orth_shift (y-x)
    have h := p.invariant δ t U μ β (translate_H hp δ t U μ) (num false x + num true x)
    rwa [map_add, translate_num hp, translate_num hp, sub_add_cancel] at h
  rw [density,N,avg_sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  have h : 0 < (Fintype.card X : ℝ) := by positivity
  field_simp

end AH
