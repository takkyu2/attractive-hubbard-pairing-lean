module

public import Pairing.PairFare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-path log price with no continuum approximation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

variable {t : Trip X B C I} {v : Route X I A A'} {K₁ : Route X I A A' → ℝ}
local notation "h₁" => Accurate a A δ u η x

variable {z : B → X → ℝ} {z' : C → X → ℝ} {ν : ℝ}
    {keep : Route X I A A' → Prop}
local notation "Θ" => ((∑ b, u b) + (∑ b, u' b))
local notation "Y₀" => fare a a' A A' δ u u' z z' P P' x y p s keep ν
local notation "B₀" => background A A' δ u u' z z' x

local notation "D₁" => toll a a' A A' δ u u' x v
local notation "q₁" => product a a' A A' δ x v

omit [Fintype X]

theorem log_fare (hη : 0 < η) (he : 12*η ≤ 1)
    (ha : h₁ v.1.2.2.1) (hb : Accurate a' A' δ u' η v.1.2.1 v.1.2.2.2)
    (hv : Y₀ v ≠ 0) :
    q₁ ≠ 0 ∧ Real.log (Y₀ v) =
      Real.log q₁ + (ν-2*Fintype.card I)*Θ - B₀ v.1 - D₁ := by
  obtain ⟨hd,hk,_⟩ := ticket hv
  have hx := exchange hη he ha hb hd ν
  rw [rebate,ite_eq_left hk,Real.exp_add] at hx
  have hz : Y₀ v * Real.exp D₁ =
      q₁ * Real.exp (-B₀ v.1 + (ν-2*Fintype.card I)*Θ) := by
    rw [fare,Real.exp_add,mul_comm (Real.exp (ν*Θ)),mul_assoc,hx,mul_assoc]
  have hn : q₁ ≠ 0 := (mul_ne_zero_iff.mp (hz ▸ mul_ne_zero hv (Real.exp_pos D₁).ne' :
    q₁ * Real.exp (-B₀ v.1 + (ν-2*Fintype.card I)*Θ) ≠ 0)).1
  have hh := congrArg Real.log hz
  rw [Real.log_mul hv (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul hn (Real.exp_pos _).ne',Real.log_exp] at hh
  exact ⟨hn,by linarith only [hh]⟩

theorem exact_fare (hη : 0 < η) (he : 12*η ≤ 1)
    (ha : h₁ v.1.2.2.1) (hb : Accurate a' A' δ u' η v.1.2.1 v.1.2.2.2)
    (hv : Y₀ v ≠ 0) (hn : jumps univ v.1.2.2.1 + jumps univ v.1.2.2.2 ≤ N) :
    |Real.log (Y₀ v) - (Real.log q₁ + (ν-2*Fintype.card I)*Θ - B₀ v.1)| ≤ N * (12*η) := by
  rw [(log_fare hη he ha hb hv).2,sub_right_comm,sub_self,zero_sub,abs_neg]
  have h := toll_le hη he ha hb
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))

end Passage
end AH.Census.Group.Heat.Motion
