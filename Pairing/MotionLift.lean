module

public import Pairing.MotionWide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Resolving periodic ambiguity by controlling the two lifted displacements at one common cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

omit [NeZero L] in
theorem short_int {a : ℤ} (h : |(a:ℝ)| < L) (he : (a : ZMod L) = 0) : a = 0 := by
  have hh {n : ℕ} (hn : (n:ℝ) < L) (hy : (n : ZMod L) = 0) : n = 0 := by
    have hv := ZMod.val_natCast_of_lt (by exact_mod_cast hn : n < L)
    rw [hy,ZMod.val_zero] at hv
    exact hv.symm
  cases a with
  | ofNat n =>
    have hn : (n:ℝ) < L := by simpa using h
    have hp := hh hn (by simpa using he)
    simp [hp]
  | negSucc n =>
    have hn : ((n+1:ℕ):ℝ) < L := by
      simpa only [Int.cast_negSucc,← Nat.cast_succ,abs_neg,Nat.abs_cast] using h
    have hp := hh hn (by simpa only [Int.cast_negSucc,← Nat.cast_succ,neg_eq_zero] using he)
    omega

omit [Fintype I] in
theorem dev_split (p : I → ℝ) (S : Finset B) (w : Word B I) (i : I) :
    dev p u S w i + dev p u Sᶜ w i = (rise w i:ℝ)-2*Θ*p i := by
  have he : lifted S w i + lifted Sᶜ w i = rise w i := sum_add_sum_compl _ _
  have ht : elapsed u S + elapsed u Sᶜ = Θ := sum_add_sum_compl _ _
  rw [dev,dev,← he,Int.cast_add,← ht]
  ring

omit [Fintype I] [NeZero L] in
theorem lift_at_join {R : ℝ} (hL : 2*R ≤ L) {w : Word B I} {S : Finset B}
    (hv : ∀ i, 2*Θ*p i = (v i:ℝ)) (hy : dest δ w = project g v)
    (hf : ∀ i, |dev p u S w i| < R) (hb : ∀ i, |dev p u Sᶜ w i| < R) :
    rise w = v := by
  funext i
  apply sub_eq_zero.mp
  apply short_int (L := L)
  · rw [Int.cast_sub,← hv,← dev_split (u := u) p S w i]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (hf i) (hb i)).trans_le
      (by rw [← two_mul]; exact hL))
  have he := project_rise g w i
  rw [hy,project,g.lay.symm_apply_apply] at he
  rw [Int.cast_sub,he,sub_self]

end AH.Census.Group.Heat.Motion
