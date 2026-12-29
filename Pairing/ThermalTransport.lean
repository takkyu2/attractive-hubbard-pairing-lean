module

public import Pairing.TransportSum
public import Pairing.EnergyError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local comparison with the interacting pair energy, before taking volume limits -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

def tariff (n : ℕ) (l r : ℝ) := 1000000000*l*(1+n:ℝ)^3*r*r

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  {w : Arc X I → ℝ} {a : X → ℝ} {A : Op X} {t U ν β r : ℝ} {S : Finset X}
  (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Admissible w a)
  (h : Region t U ν β) (ha : Bound A r) (hr : 0 ≤ r)

local notation "T" => deformed δ t U w a
local notation "J" => scale t U
local notation "l" => t/U
local notation "W" => boost δ w S A
local notation "P" => dressed δ w S l A
include hd hw h ha hr

theorem dressed_mass (S : Finset X) :
    let C := dressed δ w S l A
    |ev T β (Cᵀ * C) - ev T β (Aᵀ*A)| ≤ tariff S.card l r ∧
    |ev T β (C * Cᵀ) - ev T β (A*Aᵀ)| ≤ tariff S.card l r := by
  have hc := h.window.cold hd
  have hi : Fintype.card I ≤ 3 := by omega
  have hn := div_nonneg h.ht.le h.hU.le
  have hu := (div_le_one h.hU).mpr hc.t_le
  have hv := boost_bound δ hi hw ha hr S
  have ht := deformed_symm δ t U w a hw.rev_eq
  have hk : l*(2*r*(384*S.card*r)+(384*S.card*r)^2) ≤ tariff S.card l r := by
    unfold tariff
    linarith only [show 0 ≤ l*r^2 by positivity,show 0 ≤ l*S.card*r^2 by positivity,
      show 0 ≤ l*(S.card:ℝ)^2*r^2 by positivity,show 0 ≤ l*(S.card:ℝ)^3*r^2 by positivity]
  refine ⟨(square_error ht ha hr hv (by positivity) hn hu β).trans hk,?_⟩
  have he := square_error ht ha.transp hr hv.transp (by positivity) hn hu β
  rw [transpose_add,transpose_smul,transpose_transpose,transpose_transpose] at he
  simp only [dressed,transpose_add,transpose_smul]
  exact he.trans hk

variable (hδ : Simple δ) (hl : Away S A) (hp : Preserves A)
include hδ hl hp

theorem dressed_energy :
    |ev T β (Pᵀ * ad T P)/J - ev T β (Aᵀ * ad (effective δ w a) A)| ≤
      tariff S.card l r := by
  have hc := h.window.cold hd
  have hi : Fintype.card I ≤ 3 := by omega
  have hn := div_pos h.ht h.hU
  have hu := (div_le_one h.hU).mpr hc.t_le
  have ht := rare_deformed δ h hd hw
  have hv := boost_bound δ hi hw ha hr S
  have hj : J = 2*l*t := by unfold scale; ring
  have he := test_slow δ hi hw ha hr hl hδ ht hp ha.transp hr hp.transp hn.le
  rw [Matrix.mul_sub,ev_sub] at he
  have hf := ev_abs ht.sym (hv.transp.mul
    (slow_bound δ hi hw ha hr hl hn.le hu) (by positivity) (by positivity)) β
  have hf₁ := fine_R δ hi hw ht ha hr ha.transp hr hp.transp S
  have hf₂ := rough_R δ hi hw ht ha hr hv.transp (by positivity) S
  rw [dressed_ad δ hw hδ hl hp h.hU t,← slow,dressed,transpose_add,transpose_smul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,ev_sub,ev_smul,ev_smul,ev_add,ev_add,ev_smul,ev_smul]
  exact transport_error hn hc.Jpos hj (Nat.cast_nonneg _) hr hr he hf hf₁ hf₂

end AH.Effective
