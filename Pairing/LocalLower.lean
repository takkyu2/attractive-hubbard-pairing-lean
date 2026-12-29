module

public import Pairing.BoxTrial
public import Pairing.Insertion
public import Pairing.SlideBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform lower bounds in boxes of side sixteen healing scales -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Seed Split Copy Effective GibbsTrace

private theorem rearrange {d : ℕ} {ν M A B w : ℝ}
    (hd : d ≤ 3) (hv : 0 < ν) (hm : 1 ≤ M) (hw : 0 < w) (hs : 1024 ≤ ν*w^2)
    (ha : 0 ≤ A) (he : B ≤ A)
    (h : ν*(ν*M)*w^d/100000000000/2 ≤
      4*ν*B + 2*d*(8/w^2*A) + ν^2*(4*w)^d/10^18) :
    (ν*M)*(4*w)^d/10^15 ≤ A := by
  have h₀ : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have h₁ : (4*w)^d ≤ 64*w^d := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hd).trans (by norm_num)) (by positivity)
  have h₂ : 8/w^2 ≤ ν/128 := by rw [div_le_iff₀ (by positivity)]; linarith only [hs]
  have h₃ : 2*d*(8/w^2*A) ≤ ν*A := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (show (0:ℝ) ≤ 2 by norm_num))
      (show 0 ≤ 8/w^2*A by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right h₂ ha,mul_nonneg hv.le ha]
  have hp := zero_lt_one.trans_le hm
  apply le_of_mul_le_mul_left _ hv
  linarith only [h,h₃,mul_le_mul_of_nonneg_left he hv.le,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg ν),mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ ν^2*M),mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ν^2*w^d),
    show 0 ≤ ν^2*w^d by positivity,mul_nonneg hv.le ha]

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I] [Fintype X]
  {n s : ℕ} [NeZero n] [NeZero s] {δ : I → X} (g : Grid δ n)
  {ν M β t U : ℝ} {a : X → ℝ} {u : Arc X I → ℝ}
local notation "T" => deformed δ t U u a
local notation "d" => Fintype.card I

structure Deep (I : Type) [Fintype I] (s : ℕ) [NeZero s] (t U ν β : ℝ) : Prop where
  radius : 10000000 ≤ ν*(s:ℝ)^2
  cold : 10^24 ≤ ν*(β*scale t U)
  clean : (4*(s:ℝ))^Fintype.card I*(1000*(t/U))^2 ≤ 1/2
  cost : price I (4*s) ν * (t/U) ≤ ν^2*(4*(4*(s:ℝ)))^Fintype.card I/10^20

theorem lower (hδ : Simple δ) (hd : d = 2 ∨ d = 3) (hm : 1 ≤ M)
    (hf : Profiled I (4*s) ν M) (hu : Mild ν u a) (hc : Region t U ν β)
    (hs : Deep I s t U ν β) (hw : 4*(4*s) ≤ n) (x : X) :
    (ν*M)*(4*(4*(s:ℝ)))^d/10^15 ≤ mass g (4*(4*s)) (pop T β) x := by
  have hi : d ≤ 3 := by omega
  have hv := hc.hν
  have hn := NeZero.pos s
  have hb : 0 < (s:ℝ) := by exact_mod_cast hn
  have ht := deformed_symm δ t U u a hu.rev_eq
  have he := smooth g hw x
  obtain ⟨C,hC⟩ := divide he.inj he.unit (fun z hz => (he.out z hz).2)
  obtain ⟨v,hv',hr⟩ := box_trial g hi (by omega : 4*s ≤ n) hf hv hm hs.radius
    (interior g (4*s) x)
  have hl : Real.sqrt (1/ν) ≤ ((4*(4*s):ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hv]
    push_cast
    linarith only [hs.radius]
  have hh := insert_bound he hδ hd hu hc (periodic I _) hl
    (by rw [torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
        exact hs.cost)
    hs.cold (Y := Torus I (4*s))
    (by rw [torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]; exact hs.clean)
    hC (flat_hole g hw x hC) (contained g x) (axis_simple _ _ (by omega))
    hv'.paired hv'.unit hr (c := reward (Torus I (4*s)) ν M)
    (by have := zero_lt_one.trans_le hm; unfold reward; positivity) hv'.gain
  simp only [reward,torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,charge_sum g hw x] at hh
  have h₀ : 0 ≤ mass g (4*(4*s)) (pop T β) x := sum_nonneg fun _ _ => pop_nn ht β _
  apply rearrange hi hv hm (by positivity) (by linarith only [hs.radius]) h₀ _ hh
  simp only [content,ev_sum,ev_smul,mass]
  apply sum_le_sum
  intro y _
  apply mul_le_of_le_one_left (pop_nn ht β _)
  linarith only [he.unit (box g (4*(4*s)) x y),sq_nonneg (residue g (4*s) x (box g (4*(4*s)) x y))]

end AH.Cell
