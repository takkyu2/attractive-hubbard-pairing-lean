module

public import Pairing.QuietBill
public import Pairing.CurveMask
public import Pairing.PinAge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Occupied time along a trajectory telescopes, up to the duration of its jumps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {κ : Type} [Fintype κ] {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}
  {u w : Stamp N (width X I)} {L K : ℕ} {r : ℝ}
local notation "E₁" => Paths.used v

def spent (I : Type) [Fintype I] (T : Record X N) (P : Placed (Depth N (width X I)) X) :=
  (age I T P.leaves : ℝ) - age I T P.enters

theorem step_time {P : Placed (Depth N (width X I)) X}
    (h : P.valid ℛ) (h₀ : P.live = true) (hr : Piece.regular r (P.tile Λ))
    (hl : (foot I T P).card ≤ 4*L) :
    spent I T P ≤ diagonalTime I T P + if (P.tile Λ).charged then 8*(L:ℝ) else 0 := by
  cases P with
  | quiet a p =>
    change p = true at h₀
    subst p
    change a.BoundedBy ℛ true true at h
    have ha := age_le h (u := a.right) (v := a.left) ⟨rfl,a.lt.le,le_rfl⟩ ⟨rfl,le_rfl,a.lt.le⟩
    change (age I T a.right:ℝ) - age I T a.left ≤ (track T a).card + (0:ℝ)
    rw [add_zero,sub_le_iff_le_add,add_comm]
    exact_mod_cast ha
  | move a b =>
    rw [move_foot] at hl
    have ha := (track_le T a false).le.trans ((card_le_card subset_union_left).trans hl)
    have hb := (track_le T b true).le.trans ((card_le_card subset_union_right).trans hl)
    have hh := (near_cross h hr ha hb (u := a.right) (v := b.left)
      ⟨rfl,a.lt.le,le_rfl⟩ ⟨rfl,le_rfl,b.lt.le⟩).2.1
    change (age I T a.right:ℝ) - age I T b.left ≤ 0 + 8*(L:ℝ)
    rw [zero_add,sub_le_iff_le_add,add_comm]
    exact_mod_cast hh

omit [Fintype κ] in
theorem time_sum (p : Paths A u m v) (i : κ) :
    ∑ a, spent I T (A (v i a)) =
      (age I T (A (Paths.finish v i)).leaves:ℝ) - age I T (A (Paths.start v i)).enters := by
  unfold spent Paths.finish Paths.start
  rw [sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ
    (fun a => (age I T (A (v i a)).enters:ℝ))]
  simp only [p.link]
  abel

theorem path_time [Fintype σ]
    (p : Paths A u m v) (g : Tiled ℛ Λ A)
    (h₁ : ∀ i, w ≤ (A (Paths.finish v i)).leaves.1)
    (hl : ∀ j, (foot I T (A j)).card ≤ 4*L)
    (hr : ∀ j, Piece.regular r (pieces Λ A j))
    (hk : (univ.filter fun j => (pieces Λ A j).charged).card ≤ K) :
    Fintype.card κ * ((age I T (w,0):ℝ) - age I T (u,0)) ≤
      removedTime I T A E₁ + K * (8*(L:ℝ)) := by
  have ht : Fintype.card κ * ((age I T (w,0):ℝ) - age I T (u,0)) ≤
      ∑ j ∈ E₁, spent I T (A j) := by
    rw [p.sum_used g (fun j => spent I T (A j))]
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [time_sum p]
    exact sub_le_sub (Nat.cast_le.mpr (age_mono I T (h₁ i))) (Nat.cast_le.mpr (age_mono I T (p.left i)))
  have hh := p.strands g
  refine ht.trans ((sum_le_sum (s := E₁) (fun j hj =>
    step_time (g.valid j) (hh.live j hj) (hr j) (hl j))).trans ?_)
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  change ∑ j ∈ E₁, (if (pieces Λ A j).charged then 8*(L:ℝ) else 0) ≤ _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans hk

end AH.Sweep.Panel
