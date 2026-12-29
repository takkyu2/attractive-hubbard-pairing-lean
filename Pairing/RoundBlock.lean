module

public import Pairing.WatchTime
public import Pairing.MotionJumps
public import Pairing.ShadePay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Unit intervals and the last observation bin in each nonempty interval -/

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
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "t₀" => timed d u

def clockBlock (d : B → ℕ) (u : B → ℝ) (j : ℕ) :=
  univ.filter fun b => ⌊timed d u b⌋₊ = j

def finalBin (d : B → ℕ) (u : B → ℝ) (b : B) :=
  ∀ c ∈ clockBlock d u ⌊timed d u b⌋₊, d c ≤ d b

def lastFee (d : B → ℕ) (u : B → ℝ) (b : B) : ℝ := if finalBin d u b then 1 else 0

variable {J : ℝ}
local notation "u₁" => (fun b => ⌊timed d u b⌋₊)
local notation "D₁" => clockBlock d u
local notation "Q₁" => lastFee d u

theorem timed_nn (hu : ∀ b, 0 ≤ u b) (b : B) : 0 ≤ t₀ b :=
  sum_nonneg fun _ _ => hu _

theorem at_block (b : B) : b ∈ D₁ (u₁ b) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem block_bounds (hu : ∀ b, 0 ≤ u b) {b : B} (hb : b ∈ D₁ n) :
    (n:ℝ) ≤ t₀ b ∧ t₀ b < n+1 := by
  rw [← (mem_filter.mp hb).2]
  exact ⟨Nat.floor_le (timed_nn hu _),Nat.lt_floor_add_one _⟩

theorem block_time (hi : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (hc : ∀ b, u b ≤ 1) (n : ℕ) : elapsed u (D₁ n) ≤ 2 := by
  have h : D₁ n ⊆ period d u n (n+1) := fun b hb =>
    mem_filter.mpr ⟨mem_univ _,block_bounds hu hb⟩
  exact (elapsed_mono hu h).trans ((period_upper hi hu hc (by linarith)).trans_eq (by ring))

theorem block_sum (hu : ∀ b, 0 ≤ u b) (ht : Θ < n) (f : B → ℝ) :
    ∑ j ∈ range n, ∑ b ∈ D₁ j, f b = ∑ b, f b := by
  simp only [clockBlock,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by
    have hn : ⌊t₀ b⌋₊ < n := (Nat.floor_lt (timed_nn (d := d) hu b)).mpr ((elapsed_le hu _).trans_lt ht)
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr hn)]

theorem last_nn (b : B) : 0 ≤ Q₁ b := by
  unfold lastFee; split; exact zero_le_one; exact le_rfl

theorem last_sum (hi : Function.Injective d) (n : ℕ) :
    ∑ b ∈ D₁ n, Q₁ b ≤ 1 := by
  by_cases h : (D₁ n).Nonempty
  · obtain ⟨b,hb,hm⟩ := exists_max_image _ d h
    have hz (c) (hc : c ∈ D₁ n) (hne : c ≠ b) : Q₁ c = 0 := by
      apply ite_eq_right
      intro hf
      exact hne (hi (le_antisymm (hm _ hc)
        (hf b (by rw [(mem_filter.mp hc).2]; exact hb))))
    rw [sum_eq_single_of_mem b hb hz]
    unfold lastFee; split <;> simp
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact zero_le_one

end AH.Census.Group.Heat.Motion
