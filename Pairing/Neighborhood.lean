module

public import Pairing.SingCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Electron number and local kinetic budget on overlapping supports -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Split Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {t U ν M β : ℝ} {u : Arc X I → ℝ} {a : X → ℝ} {A : Op X}
local notation "d" => Fintype.card I
local notation "T" => deformed δ t U u a

omit [AddCommGroup X] in
theorem pair_amount (ha : A.IsSymm) (β : ℝ) (x : X) :
    2*pop A β x ≤ amount A β x := by
  have hh := ev_square ha β (mismatch x)
  rw [mismatch_t,mismatch_sq] at hh
  rw [amount,pop,siteN,site_decomposition,ev_add,ev_add]
  linarith only [hh]

omit [Fintype X] [Nonempty I] [NeZero n] in
theorem translate (F : X → ℝ) (x y : X) :
    Cell.mass g w (fun z => F (z+y)) x = Cell.mass g w F (x+y) := by
  apply sum_congr rfl
  intro z _
  rw [box,box,add_right_comm]

variable (hδ : Simple δ) (hd : Dilute (Fintype.card I) ν M) (hc : Region t U ν β) (hu : Mild ν u a)
  (hw : Wide I w t U ν) (hn : 4*w ≤ n)
include hδ hd hc hu hw hn
theorem count_upper (x : X) :
    Cell.mass g w (amount T β) x ≤ 30000000*(ν*M)*(w:ℝ)^d := by
  have ht := deformed_symm δ t U u a hu.rev_eq
  have he (z : X) : amount T β z ≤ ν + 2*pop T β z := by
    have hr := (rare_deformed δ hc hd.dim hu.toAdmissible).small z
    have hb := pow_le_pow_left₀ (rms_nonneg ..) hr 2
    rw [rms_sq ht,mismatch_t,mismatch_sq,mul_pow] at hb
    rw [amount,siteN,site_decomposition,ev_add,ev_add,pop]
    linarith only [hb,region_sq hc]
  apply (sum_le_sum (s := univ) fun y _ => he (box g w x y)).trans
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    torus_card,Nat.cast_pow]
  have hh := Cell.upper g hδ hd hu hc hw hn x
  unfold Cell.mass at hh
  have hv := hc.hν
  linarith only [hh,mul_le_mul_of_nonneg_right hd.norm (by positivity : 0 ≤ ν*(w:ℝ)^d),
    show 0 ≤ ν*(w:ℝ)^d by positivity]

theorem load_upper (x : X) :
    Cell.mass g (4*w) (load δ T β ν) x ≤ 10^9*(ν*M)*(4*(w:ℝ))^d := by
  have he (z : X) : Cell.mass g w (load δ T β ν) z ≤ 10^9*(ν*M)*(w:ℝ)^d := by
    let F := amount T β
    have h (j : Dir I) : (∑ y, F (near δ (box g w z y) j)) ≤ 30000000*(ν*M)*(w:ℝ)^d :=
      (translate g (w := w) F z (offset δ j)).le.trans (count_upper g hδ hd hc hu hw hn _)
    have hh := sum_le_sum (s := univ) fun j _ => h j
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,dir_card,Nat.cast_mul,Nat.cast_ofNat] at hh
    have hk := count_upper g hδ hd hc hu hw hn z
    have h₀ : (d:ℝ) ≤ 3 := by
      have := hd.dim
      exact_mod_cast (show d ≤ 3 by omega)
    simp only [Cell.mass,load,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      torus_card,Nat.cast_pow] at hk ⊢
    unfold F at hh
    have hv := hc.hν
    have hm := zero_lt_one.trans_le hd.norm
    linarith only [hk,hh,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ ν*M*(w:ℝ)^d),
      mul_le_mul_of_nonneg_right hd.norm (by positivity : 0 ≤ ν*(w:ℝ)^d),
      show 0 ≤ ν*(w:ℝ)^d by positivity]
  exact (enclose (k := 4) g _ x he).trans_eq (by push_cast; rw [mul_pow]; ring)

end AH.Swarm
