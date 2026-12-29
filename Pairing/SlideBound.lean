module

public import Pairing.Plateau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform density control by optimizing the position of the inner box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Split GibbsTrace Effective

private theorem slide {d : ℕ} {D A V w ν M : ℝ} (hd : d = 2 ∨ d = 3)
    (hv : 0 < ν) (hm : 1 ≤ M) (hw : 0 < w) (hs : 1024 ≤ ν*w^2)
    (hn : 0 ≤ A) (ha : A ≤ D) (he : V ≤ (4:ℝ)^d*A)
    (h : ν*D ≤ 100000*ν*(ν*M)*(4*w)^d + (2*d * (8/w^2 * V))/12) :
    A ≤ 10000000*(ν*M)*w^d := by
  have he' : 8/w^2 * V ≤ 8/w^2 * ((4:ℝ)^d*A) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hw' : 8/w^2 ≤ ν/128 := by rw [div_le_iff₀ (by positivity)]; linarith only [hs]
  have hb := he'.trans (mul_le_mul_of_nonneg_right hw' (by positivity))
  have hh := (mul_le_mul_of_nonneg_left ha hv.le).trans h
  apply le_of_mul_le_mul_left _ hv
  have hp := zero_lt_one.trans_le hm
  rcases hd with rfl|rfl <;> norm_num at hh hb ⊢ <;>
    linarith only [hh,hb,mul_nonneg hv.le hn,show 0 ≤ ν^2*M*w^2 by positivity,
      show 0 ≤ ν^2*M*w^3 by positivity]

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I] [Fintype X]
  {n w : ℕ} [NeZero n] [NeZero w] {δ : I → X} (g : Grid δ n)
  {ν M β t U : ℝ} {a : X → ℝ} {u : Arc X I → ℝ}

def price (I : Type) [Fintype I] (w : ℕ) [NeZero w] (ν : ℝ) :=
  toll (axis (4*w) : I → Torus I (4*w)) ν

structure Wide (I : Type) [Fintype I] (w : ℕ) [NeZero w] (t U ν : ℝ) : Prop where
  radius : 1024 ≤ ν*(w:ℝ)^2
  cost : price I w ν * (t/U) ≤ ν^2*(4*(w:ℝ))^Fintype.card I

local notation "T" => deformed δ t U u a
local notation "d" => Fintype.card I

theorem upper (hδ : Simple δ) (hd : Dilute d ν M) (hu : Mild ν u a) (hc : Region t U ν β)
    (hs : Wide I w t U ν) (hw : 4*w ≤ n) (z : X) :
    mass g w (pop T β) z ≤ 10000000*(ν*M)*(w:ℝ)^d := by
  have hv := hc.hν
  have hb : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  obtain ⟨y,_,hy⟩ := exists_max_image univ (mass g w (pop T β)) univ_nonempty
  let x := y - g.lay (step n w (core I))
  have ht := deformed_symm δ t U u a hu.rev_eq
  have he := core_le g hw x ht β
  rw [show x+g.lay (step n w (core I)) = y from sub_add_cancel ..] at he
  have hl : Real.sqrt (1/ν) ≤ ((4*w:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hv]
    push_cast
    linarith only [hs.radius]
  have hk : toll (axis (4*w) : I → Torus I (4*w)) ν * (t/U) ≤
      ν^2*Fintype.card (Torus I (4*w)) := by
    rw [torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact hs.cost
  have h := patch_mass (smooth g hw x) hδ hd hu hc (periodic I (4*w)) hl hk
  rw [torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,charge_sum g hw x] at h
  apply (hy z (mem_univ _)).trans
  have hf := enclose (k := 4) g (pop T β) x (fun b => hy b (mem_univ _))
  rw [Nat.cast_ofNat] at hf
  exact slide hd.dim hv hd.norm hb hs.radius
    (sum_nonneg fun _ _ => pop_nn ht β _) he hf h

end AH.Cell
