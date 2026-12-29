module

public import Pairing.MotionUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform maximal bounds for all axes and both signs before a cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
variable {𝒮 : Finset (Finset B)} {a R : ℝ}
open Stopping

def leaves (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (R : ℝ) (w : Word B I) :=
  ∃ S ∈ 𝒮, ∃ i, R ≤ |dev p u S w i|

def signed (q : ℝ) (b : Bool) := if b then -q else q

omit [Fintype I] [Fintype B] in
theorem choose_sign (hq : 0 ≤ q) {w : Word B I} (h : leaves 𝒮 p u R w) :
    ∃ j : Dir I, deviates 𝒮 p u j.1 (signed q j.2) (q*R) w := by
  obtain ⟨S,hS,i,hi⟩ := h
  have he := mul_le_mul_of_nonneg_left hi hq
  rcases le_total 0 (dev p u S w i) with h|h
  · rw [abs_of_nonneg h] at he
    exact ⟨(i,false),S,hS,he⟩
  rw [abs_of_nonpos h,mul_neg,← neg_mul] at he
  exact ⟨(i,true),S,hS,he⟩

theorem signed_sq (q : ℝ) (b : Bool) : signed q b ^ 2 = q^2 := by cases b <;> simp [signed]

theorem signed_le (hq : 0 ≤ q) (hq' : q ≤ 1) (b : Bool) : |signed q b| ≤ 1 := by
  cases b <;> simp [signed,abs_of_nonneg hq,hq']

def tail (I : Type) [Fintype I] (T q R : ℝ) :=
  2*(Fintype.card I:ℝ) * Real.exp (-(q*R-2*q^2*T))

theorem wide (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hc : Ordered 𝒮) (ht : ∀ S ∈ 𝒮, elapsed u S ≤ T) (R : ℝ) :
    restricted (drift p) u (leaves 𝒮 p u R) ≤ tail I T q R := by
  apply (union_le (drift_nn hp) hu
    (fun j : Dir I => deviates 𝒮 p u j.1 (signed q j.2) (q*R)) (fun _ => choose_sign hq)).trans
  apply (sum_le_sum fun j _ => deviation hp (signed_le hq hq' j.2) hu hc ht j.1 (q*R)).trans_eq
  simp only [signed_sq,sum_const,card_univ,nsmul_eq_mul,dir_card,Nat.cast_mul,Nat.cast_ofNat,tail]

include g in
theorem wide_end (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (hc : Ordered 𝒮) (ht : ∀ S ∈ 𝒮, elapsed u S ≤ T) (he : 2*σ^2 ≤ Θ-T)
    (R : ℝ) (y : X) :
    restricted (drift p) u (fun w => leaves 𝒮 p u R w ∧ dest δ w = y) ≤
      tail I T q R * (8/σ)^Fintype.card I := by
  apply (union_le (drift_nn hp) hu
    (fun j : Dir I => fun w => deviates 𝒮 p u j.1 (signed q j.2) (q*R) w ∧ dest δ w = y)
    (fun _ h => (choose_sign hq h.1).imp fun _ hj => ⟨hj,h.2⟩)).trans
  apply (sum_le_sum fun j _ => deviation_end g hp (signed_le hq hq' j.2) hu hl hs hL hc ht he
    j.1 (q*R) y).trans_eq
  simp only [signed_sq,sum_const,card_univ,nsmul_eq_mul,dir_card,Nat.cast_mul,Nat.cast_ofNat,
    tail,mul_assoc]

end AH.Census.Group.Heat.Motion
