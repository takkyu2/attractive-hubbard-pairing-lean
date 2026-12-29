module

public import Pairing.HeatFourier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer displacements of a word before reduction modulo the period -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

variable [Fintype B] {u : B → ℝ} {σ : ℝ}

def hop (v : Option (Dir I)) (i : I) : ℤ :=
  direction (fun j => if j = i then (1:ℤ) else 0) v

def rise (s : Word B I) (i : I) : ℤ := ∑ b, hop (s b) i

def mileage (y : X) := ∑ i, Spectral.dist (g.lay.symm y i)

omit [Fintype I] [NeZero L] in
theorem project_hop (v : Option (Dir I)) (i : I) :
    g.lay.symm (direction δ v) i = (hop v i : ZMod L) := by
  have he (j : I) : g.lay.symm (δ j) = axis L j := by rw [← g.along,g.lay.symm_apply_apply]
  rcases v with _|⟨j,b⟩
  · simp [direction,hop]
  cases b <;> simp [hop,direction,AH.offset,he,axis,eq_comm]

omit [Fintype I] [NeZero L] in
theorem project_rise (s : Word B I) (i : I) :
    g.lay.symm (dest δ s) i = (rise s i : ZMod L) := by
  simp only [dest,map_sum,Finset.sum_apply,project_hop,rise,Int.cast_sum]

theorem int_dist (a : ℤ) : Spectral.dist (a : ZMod L) ≤ a.natAbs := by
  have hn (n : ℕ) : Spectral.dist (n : ZMod L) ≤ n :=
    (min_le_left ..).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le ..)
  have he (z : ZMod L) : Spectral.dist (-z) = Spectral.dist z := by
    by_cases h : z = 0
    · simp [h]
    have : NeZero z := ⟨h⟩
    unfold Spectral.dist
    rw [ZMod.val_neg_of_ne_zero z,Nat.sub_sub_self z.val_lt.le,min_comm]
  cases a with
  | ofNat n => simpa using hn n
  | negSucc n => simpa only [Int.cast_negSucc,← Nat.cast_succ,Int.natAbs_negSucc,he] using hn (n+1)

theorem miles_le (s : Word B I) :
    (mileage g (dest δ s) : ℝ) ≤ ∑ i, |(rise s i : ℝ)| := by
  rw [mileage,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [project_rise,← Int.cast_abs]
  have h := int_dist (L := L) (rise s i)
  exact_mod_cast (show (Spectral.dist ((rise s i : ℤ) : ZMod L) : ℤ) ≤ |rise s i| by
    rcases le_total 0 (rise s i) with p|p
    · rw [abs_of_nonneg p]; omega
    rw [abs_of_nonpos p]; omega)

theorem dot_hop (v : Option (Dir I)) (ξ : I → ℝ) :
    direction ξ v = ∑ i, ξ i * (hop v i : ℝ) := by
  rcases v with _|⟨j,b⟩
  · simp [direction,hop]
  cases b <;> simp [hop,direction,AH.offset]

theorem dot_rise (s : Word B I) (ξ : I → ℝ) :
    dest ξ s = ∑ i, ξ i * (rise s i : ℝ) := by
  simp only [dest,dot_hop,rise,Int.cast_sum,Finset.mul_sum]
  rw [sum_comm]

end AH.Census.Group.Heat
