module

public import Pairing.RingErase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The conditional probability of a moving window on an unchanged clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {T' : Record X (side n)} {l r l' r' i : ℕ}
local notation "Φ'" => projected e S T'
local notation "τ₀" => (β * scale t U)

omit [Fintype X] [AddCommGroup X]

def chooseTime (T : Record X (side n)) (b : Bin n) (R : Tape n J)
    (j k : J) (t β : ℝ) (h : ℕ) (i : Fin b.len) : ℝ :=
  (if i.val ∈ choices b R j k h then liveAmplitude T b R j k t β i ^ 2 else 0) /
    liveMass T b R j k t β h

variable {R : Tape n J} {u : Fin b.len}

theorem live_nn : 0 ≤ liveMass T b R j k t β h := sum_nonneg fun _ _ => sq_nonneg _

theorem time_nn : 0 ≤ chooseTime T b R j k t β h u :=
  div_nonneg (by split; exact sq_nonneg _; exact le_rfl) live_nn

private theorem total :
    ∑ u : Fin b.len, (if u.val ∈ choices b R j k h then liveAmplitude T b R j k t β u ^ 2 else 0) =
      liveMass T b R j k t β h := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ choices b R j k h then
    liveAmplitude T b R j k t β i ^ 2 else 0),← sum_filter]
  have he : (range b.len).filter (· ∈ choices b R j k h) = choices b R j k h := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)
  rw [he,liveMass]

theorem sum_chooseTime :
    ∑ u, chooseTime T b R j k t β h u ≤ 1 := by
  simp only [chooseTime,← sum_div,total]
  rcases eq_or_ne (liveMass T b R j k t β h) 0 with he|he
  · simp [he]
  exact (div_self he).le

theorem clock_time (hs : b.indices ⊆ S) (hc : sameClock T T') :
    chooseTime T b Φ j k t β h u = chooseTime T' b Φ' j k t β h u := by
  unfold chooseTime
  rw [same_choices hs hc,same_live hs hc,same_price hs hc]

theorem split_time (hi : u.val ∈ choices b R j k h) :
    liveAmplitude T b R j k t β u ^ 2 =
      liveMass T b R j k t β h * chooseTime T b R j k t β h u := by
  unfold chooseTime
  rw [ite_eq_left hi]
  by_cases he : liveMass T b R j k t β h = 0
  · rw [he,zero_mul]
    exact le_antisymm ((single_le_sum (f := fun i => liveAmplitude T b R j k t β i ^ 2)
      (fun _ _ => sq_nonneg _) hi).trans_eq he) (sq_nonneg _)
  rw [mul_div_cancel₀ _ he]

variable [AddCommGroup X] [Fintype B]

omit [Fintype I] in
theorem Prepared.rate (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (hc : η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (a : B) (hj : F j = c) (hk : F k = c) (hn : j ≠ k) :
    liveMass T (D a) Φ j k t β h ≤ (1+6*η) * duration (D a).indices τ₀ := by
  have hh := g.live_rates ht hβ hU hη hc hg a hj hk hn
  linarith only [(le_abs_self _).trans hh.le]

end AH.Census.Group
