module

public import Pairing.LocalLower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Explicit spatial and temperature scales and the order of parameter choices -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter Topology
namespace AH.Swarm
open Spectral Cell Split

variable {ν K : ℝ}
structure Small (K ν : ℝ) : Prop where
  large : 10^25 ≤ K
  pos : 0 < ν
  tiny : ν ≤ 1/1000000
  scale : (K+1)^2*ν ≤ 1/10^12

namespace Small
variable (h : Small K ν)
include h

theorem hk : 4 ≤ K := by linarith only [h.large]
theorem one : ν ≤ 1 := by linarith only [h.tiny]
theorem ne : NeZero (cell K ν) := by
  have he : 4 ≤ cell K ν := by exact_mod_cast cell_four h.hk h.pos h.one
  exact ⟨by omega⟩

theorem radius : 10^50 ≤ ν*(cell K ν:ℝ)^2 := by
  have hv := h.pos
  have hk : 0 < K := by linarith only [h.large]
  have he := (div_le_iff₀ (Real.sqrt_pos.mpr hv)).mp (Nat.le_ceil (K/Real.sqrt ν))
  have hp := pow_le_pow_left₀ hk.le he 2
  rw [mul_pow,Real.sq_sqrt hv.le] at hp
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^25) h.large 2
  rw [show (10:ℝ)^50 = (10^25)^2 by norm_num]
  exact hh.trans (hp.trans_eq (mul_comm ..))

theorem sparse : 8192*(ν*logCell K ν) ≤ 1 := by
  have hv := h.pos
  have hk : 0 < K := by linarith only [h.large]
  have hs := Real.sqrt_pos.mpr hv
  have hl := Real.sqrt_le_one.mpr h.one
  have hb : (K+1)*Real.sqrt ν ≤ 1/1000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hv.le]
    exact h.scale.trans (by norm_num)
  have he : ν*(cell K ν:ℝ) ≤ (K+1)*Real.sqrt ν := by
    apply (mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ K / Real.sqrt ν)).le hv.le).trans
    rw [← Real.sq_sqrt hv.le,Real.sqrt_sq hs.le]
    field_simp
    nlinarith only [hl,hs]
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < cell K ν from
    (by norm_num : (0:ℝ) < 4).trans_le (cell_four h.hk hv h.one))
  unfold logCell
  linarith only [mul_le_mul_of_nonneg_left hh hv.le,hb,he,hv]

theorem three : Dilute (Fintype.card (Fin 3)) ν 1 := by
  rw [Fintype.card_fin]
  refine ⟨.inr rfl,le_rfl,by linarith only [h.tiny],?_⟩
  intro q _ _ I _ hd
  rw [mul_one]; exact cap_three _ _ hd

theorem two : Dilute (Fintype.card Bool) ν (logCell K ν) := by
  rw [Fintype.card_bool]
  have hm := one_le_logCell h.hk h.pos h.one
  refine ⟨.inl rfl,hm,h.sparse,?_⟩
  intro q _ he I _ hd
  have hv := h.pos
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hb : ((2*q:ℕ):ℝ) ≤ (cell K ν:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hv)]
    apply le_trans _ h.hk
    push_cast
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hv.le]
    linarith only [he,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ν*(q:ℝ)^2)]
  apply (cap_two _ _ hd).trans
  have he' := Real.log_le_log (by push_cast; positivity) hb
  unfold logCell at hm ⊢
  linarith only [he',hm]

end Small
end AH.Swarm
