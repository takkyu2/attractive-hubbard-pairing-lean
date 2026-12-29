module

public import Pairing.Legible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Scales for the long and short pin gaps -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group

def dilate (t U : ℝ) := Real.exp (Real.log (U/t)/100)

theorem dilate_spec {t U : ℝ} (ht : 0 < t) (hU : 0 < U) :
    dilate t U ^ 100 = U/t := by
  rw [dilate,← Real.exp_nat_mul]
  norm_num
  rw [show 100*(Real.log (U/t)/100) = Real.log (U/t) by ring,Real.exp_log (by positivity)]

theorem eventually_dilate {P : ℝ → Prop} (h : ∀ᶠ y in atTop, P y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ε → P (dilate t U) := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 h
  let b := max y 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨1/b^100,by positivity,?_⟩
  intro t U ht hU hc
  apply hy
  apply (le_max_left y 1).trans
  apply le_of_pow_le_pow_left₀ (by norm_num : (100:ℕ) ≠ 0) (Real.exp_pos _).le
  change b^100 ≤ dilate t U ^ 100
  rw [dilate_spec ht hU,le_div_iff₀ ht,mul_comm]
  rw [div_lt_div_iff₀ hU (by positivity),one_mul] at hc
  exact hc.le

structure GapScales (x y : ℝ) (L h : ℕ) : Prop where
  pos : 0 < x
  wide : 1 ≤ y
  lo : 2*y ≤ x*L
  hi : x*L ≤ 3*y
  wait : 1/y ≤ ((h+1:ℕ):ℝ)*x
  cap : ((h+1:ℕ):ℝ)*x ≤ 2/y
  fits : h+1 ≤ L

theorem gap_scales {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y) (hs : x ≤ 1/y) :
    ∃ L h, GapScales x y L h := by
  have hp := zero_lt_one.trans_le hy
  have hu : 1/y ≤ 1 := (div_le_one hp).mpr hy
  let L := ⌈2*y/x⌉₊
  let H := ⌈(1/y)/x⌉₊
  have h₁ : 2*y ≤ x*L := by
    rw [mul_comm x]; exact (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have h₂ : x*L ≤ 3*y := by
    have hh : (L:ℝ) ≤ 2*y/x+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have he := (le_div_iff₀ hx).mp (show (L:ℝ)-1 ≤ 2*y/x by linarith)
    linarith
  have h₃ : 1/y ≤ (H:ℝ)*x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have h₄ : (H:ℝ)*x ≤ 2/y := by
    have hh : (H:ℝ) ≤ 1/y/x+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have he := (le_div_iff₀ hx).mp (show (H:ℝ)-1 ≤ 1/y/x by linarith)
    rw [show 2/y = 1/y + 1/y by ring]
    linarith
  have h₅ : H ≤ L := by
    rw [show 2/y = 1/y + 1/y by ring] at h₄
    have hh : (H:ℝ) ≤ L := le_of_mul_le_mul_right (by linarith) hx
    exact_mod_cast hh
  have h₆ : 0 < H := Nat.ceil_pos.mpr (by positivity)
  refine ⟨L,H-1,?_⟩
  refine ⟨hx,hy,h₁,h₂,?_,?_,?_⟩ <;> rw [Nat.sub_add_cancel h₆] <;> assumption

end AH.Census.Group
