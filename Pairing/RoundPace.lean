module

public import Pairing.RoundExact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Pacing the observation cost by the number of jumps in each unit interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : ℝ}
local notation "D₁" => clockBlock d u
local notation "Q₁" => lastFee d u

def paced (d : B → ℕ) (u : B → ℝ) (J : ℝ) (w : Word B I) :=
  ∀ j, (jumps (clockBlock d u j) w:ℝ) ≤ J

theorem pace_bound (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (hi : Function.Injective d)
    (hc : ∀ b, u b ≤ 1) (ht : Θ < n) (hJ : 0 ≤ J) :
    restricted (drift p) u (fun w => ¬paced d u J w) ≤
      n * Real.exp (-(J-8*d₀)) := by
  apply (union_le (drift_nn hp) hu
    (fun j : Fin n => fun w => J ≤ (jumps (D₁ j.val) w:ℝ)) ?_).trans
  · apply (sum_le_sum fun j _ => many_jumps hp hu (D₁ j.val) J).trans
    apply le_trans _ (show ∑ _ : Fin n, Real.exp (-(J-8*d₀)) = n * Real.exp (-(J-8*d₀))
      by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]).le
    refine sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_left (block_time hi hu hc j.val)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  intro w hw
  obtain ⟨j,hj⟩ := not_forall.mp hw
  have hj' := lt_of_not_ge hj
  have he : (D₁ j).Nonempty := by
    by_contra! hn
    simp [jumps,hn] at hj'
    exact hj'.not_ge hJ
  obtain ⟨b,hb⟩ := he
  have hhb := (block_bounds hu hb).1.trans_lt ((elapsed_le hu _).trans_lt ht)
  exact ⟨⟨j,by exact_mod_cast hhb⟩,hj'.le⟩

omit [Fintype I] [Fintype B] in
theorem paid_moves (S : Finset B) (w : Word B I) :
    ∑ b ∈ S, move (w b) = (jumps S w:ℝ) := by
  have he (b) : move (w b) = if w b ≠ none then 1 else 0 := by
    simp [move,ite_not]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,jumps]

omit [Fintype I] in
theorem paid_block (hi : Function.Injective d) (h : paced d u J w) (j : ℕ) :
    ∑ b ∈ D₁ j, (Q₁ b + move (w b)) ≤ 1+J := by
  rw [sum_add_distrib,paid_moves]
  exact add_le_add (last_sum hi j) (h j)

theorem last_total (hi : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (ht : Θ < n) :
    ∑ b, Q₁ b ≤ (n:ℝ) := by
  rw [← block_sum (d := d) hu ht]
  exact (sum_le_sum fun j _ => last_sum hi j).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one,card_range])

end AH.Census.Group.Heat.Motion
