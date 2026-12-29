module

public import Pairing.DyadicGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only one of many thermal intervals is subjected to the gauge ramp -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH.TimeGauge
open Board

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

theorem finite_ramp (A : M) (v : ι → ℝ) (m n : ℕ) (hn : 0 < n) :
    (weight ((2^m:ℕ) • v) * A^(2^m*(n+n))).trace ≤
    max (moment (2^m*n) A)
      (max (moment (2^m*n) (weight v*A))
        (moment (2^m*n) (gauge ((2^m:ℕ) • v) (weight v*A)))) := by
  let B := weight v*A
  let k := (2:ℕ)^m
  let s := insert A ((range k).image (fun j => gauge (j • v) B))
  have he := climb (s := s) v A k (fun i hi => mem_insert_of_mem
    (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have hp := Board.power (show A ∈ s from mem_insert_self ..) (k*(n+n-1))
  have h := combine he hp
  rw [mul_assoc,← pow_add,show k+k*(n+n-1) = k*(n+n) by
    rw [Nat.add_comm k,← Nat.mul_succ]; congr 1; omega, Nat.mul_add] at h
  obtain ⟨a,ha,hb⟩ := maximum_word (by unfold k; positivity : 0 < k*n) h
  rw [Nat.mul_add]
  apply hb.trans
  rcases mem_insert.mp ha with rfl|ha
  · exact le_max_left ..
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (ramp (by unfold k; positivity : 0 < k*n) B v m i
    (mem_range.mp hi).le).trans (le_max_right ..)

theorem step_times {k : ℕ} (hk : 0 < k) {E : Type} [AddCommMonoid E] [Module ℝ E] (v : E) :
    k • (dt k • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,dt,
    mul_inv_cancel₀ (by positivity : (k:ℝ) ≠ 0),one_smul]

theorem step_power {k : ℕ} (hk : 0 < k) (A : M) :
    exp (dt k • A)^k = exp A := by rw [← Matrix.exp_nsmul,step_times hk]

def small (k : ℕ) (v : ι → ℝ) (A : M) :=
  weight (dt k • v) * exp (dt k • A)

theorem finite_trace {A : M} (ha : A.IsSymm) (v : ι → ℝ) (m n : ℕ) (hn : 0 < n) :
    (weight v * exp A).trace ≤ max (exp A).trace
      (max (moment (2^m*n) (small (2^m) v (dt (n+n) • A)))
        (moment (2^m*n) (small (2^m) v (dt (n+n) • gauge v A)))) := by
  let k := (2:ℕ)^m
  let D := dt (n+n) • A
  let Q := exp (dt k • D)
  have hk : 0 < k := by unfold k; positivity
  have ht : Qᵀ = Q := by
    unfold Q D
    rw [← Matrix.exp_transpose,transpose_smul,transpose_smul,ha.eq]
  have he : Q^(k*(n+n)) = exp A := by
    rw [pow_mul,show Q^k = exp D from step_power hk _,step_power (by omega)]
  have h₀ : moment (k*n) Q = (exp A).trace := by
    rw [moment,ht,← sq,← pow_mul,show 2*(k*n) = k*(n+n) by ring,he]
  have hh : gauge v (weight (dt k • v)*Q) = small k v (dt (n+n) • gauge v A) := by
    have hf : gauge v (weight (dt k • v)) = weight (dt k • v) := (shift_diag _ _).gauge_fixed
    unfold Q D
    rw [gauge_mul,hf,← gauge_exp,gauge_scale,gauge_scale]
    rfl
  have h := finite_ramp Q (dt k • v) m n hn
  rw [step_times hk,he,h₀,hh] at h
  exact h

end AH.TimeGauge
