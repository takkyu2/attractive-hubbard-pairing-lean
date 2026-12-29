module

public import Pairing.Divide
public import Pairing.ChannelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Pullbacks of pair operators on the two legs of the isometry -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open Effective Tensor Copy Kraus

variable {X Y : Type} [Fintype X] [Fintype Y]
  {C : Iso X Y} {f : Y → X} {p q : X → ℝ}
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R" => Tensor.right (Fock X) (Fock Y)

def front (C : Iso X Y) : Op X →ₗ[ℝ] Op X where
  toFun A := Cᵀ * L A * C
  map_add' A B := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def back (C : Iso X Y) : Op Y →ₗ[ℝ] Op X where
  toFun A := Cᵀ * R A * C
  map_add' A B := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def grad (p : X → ℝ) (x y : X) :=
  (p x • b x - p y • b y)ᵀ * (p x • b x - p y • b y)

structure Divider (f : Y → X) (p q : X → ℝ) (C : Iso X Y) extends
    Passive (univ.image f) C where
  outer : ∀ x, L (b x)*C = q x • (C * b x)
  inner : ∀ y, R (b y)*C = p (f y) • (C * b (f y))
  clean : ∀ y, R (mismatch y)*C = 0

theorem divide (hf : Function.Injective f) (h : ∀ x, (p x)^2+(q x)^2 = 1)
    (hq : ∀ x ∉ Set.range f, q x = 1) : ∃ C, Divider f p q C := by
  obtain ⟨C,hc⟩ := partial_exists (p := p ∘ f) (q := q) hf (fun j => h (f j)) univ
  refine ⟨C,hc.toPassive,fun x => ?_,fun j => hc.taken j (mem_univ j),hc.clean⟩
  by_cases hx : x ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hx
    exact hc.kept _ (mem_univ _)
  have he : x ∉ univ.image f := by simpa [Set.mem_range] using hx
  rw [hq _ hx,one_smul]
  exact (hc.fixed x he true).1.mul (hc.fixed x he false).1

theorem front_unit {S : Finset X} (hc : Passive S C) : front C 1 = 1 := by
  change Cᵀ * L 1 * C = _
  rw [map_one,Matrix.mul_one,hc.iso]

theorem pull {B D : Matrix2 X Y} {A E : Op X}
    (hi : Cᵀ*C = 1) (hb : B*C = C*A) (hd : D*C = C*E) :
    Cᵀ * (Bᵀ*D) * C = Aᵀ*E := by
  have e := congrArg Matrix.transpose hb
  rw [transpose_mul,transpose_mul] at e
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,hd,← Matrix.mul_assoc,Matrix.mul_assoc Aᵀ,
    hi,Matrix.mul_one]

namespace Divider
variable (h : Divider f p q C)
include h

theorem pair_outer (x z : X) :
    front C (pair x z) = (q x*q z) • pair x z := by
  have e (y : X) : L (b y) * C = C * (q y • b y) := by rw [h.outer,Matrix.mul_smul]
  change Cᵀ * L ((b x)ᵀ * b z) * C = _
  rw [map_mul,← left_t,pull h.iso (e x) (e z),transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]; rfl

theorem double_outer (x : X) :
    front C (pair x x) = (q x)^2 • pair x x := by rw [h.pair_outer,sq]

theorem double_inner (j : Y) :
    back C (pair j j) = (p (f j))^2 • pair (f j) (f j) := by
  have he : R (b j)*C = C*(p (f j) • b (f j)) := by rw [h.inner,Matrix.mul_smul]
  change Cᵀ * R ((b j)ᵀ * b j) * C = _
  rw [map_mul,← right_t,pull h.iso he he,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,sq]; rfl

theorem gradient_inner (i j : Y) :
    back C (pairGrad i j) = grad p (f i) (f j) := by
  have he : R (b i - b j)*C = C*(p (f i) • b (f i)-p (f j) • b (f j)) := by
    rw [map_sub,Matrix.sub_mul,h.inner,h.inner,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul]
  change Cᵀ * R ((b i-b j)ᵀ * (b i-b j)) * C = _
  rw [map_mul,← right_t,pull h.iso he he]; rfl

theorem gradient_outer (x z : X) :
    front C (pairGrad x z) = grad q x z := by
  have he : L (b x-b z)*C = C*(q x • b x-q z • b z) := by
    rw [map_sub,Matrix.sub_mul,h.outer,h.outer,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul]
  change Cᵀ * L ((b x-b z)ᵀ * (b x-b z)) * C = _
  rw [map_mul,← left_t,pull h.iso he he]; rfl

theorem no_single (j : Y) : back C (mismatch j) = 0 := by
  change Cᵀ * R (mismatch j) * C = _
  rw [Matrix.mul_assoc,h.clean,Matrix.mul_zero]

theorem both_outer {x z : X} (he : x ≠ z) :
    front C (countBoth x z) = (q x*q z)^2 • countBoth x z := by
  have hn : countBoth x z = (b x*b z)ᵀ * (b x*b z) := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (b x)ᵀ,← pair,
      (d_b_comm he).eq,← Matrix.mul_assoc,← pair,(pair_comm ..).eq]; rfl
  have e : L (b x*b z)*C = C*((q x*q z) • (b x*b z)) := by
    rw [map_mul,Matrix.mul_assoc,h.outer,Matrix.mul_smul,← Matrix.mul_assoc,
      h.outer,Matrix.smul_mul,smul_smul,mul_comm (q z),Matrix.mul_smul,Matrix.mul_assoc]
  change Cᵀ * L (countBoth x z) * C = _
  rw [hn,map_mul,← left_t,pull h.iso e e,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,sq]

end Divider
end AH.Split
