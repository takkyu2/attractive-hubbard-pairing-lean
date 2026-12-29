module

public import Pairing.TrioSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact time and relative position of a block in a four-way split -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "N₇" => side n

variable {a b c d r s : ℕ} {τ : ℝ}
local notation "𝔗₂" => (p = c+((a+b)+d))
local notation "𝔗₃" => Heat.ticks 𝓓₇ τ
local notation "δ₉" => (dt N₇ * τ)

variable {f : Slot r → Slot p}

theorem period_time (hf : RangeAt f s) :
    ∑ j, 𝔗₃ (f j) = (r:ℝ)*((F.period:ℝ)*δ₉) := by
  have h₁ j : 𝔗₃ (f j) = (F.extent j.2:ℝ)*δ₉ := by
    rw [Heat.ticks,F.bin_time,(hf j).2]
  rw [Fintype.sum_prod_type]
  simp only [h₁,Fintype.sum_option,Fintype.card_bool,extent,period,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem before_block (hf : RangeAt f s) {e : ℕ} (he : s+r ≤ e) (j : Slot r) :
    (F.bins (f j)).stop ≤ F.offset+e*F.period := by
  rw [F.last]
  refine (F.contained _).2.trans ?_
  rw [beginAt,(hf j).1,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem after_block (hf : RangeAt f s) {e : ℕ} (he : e ≤ s) (j : Slot r) :
    F.offset+e*F.period ≤ (F.bins (f j)).first := by
  rw [F.first]
  refine le_trans ?_ (F.contained _).1
  rw [beginAt,(hf j).1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem divide_mid (h : 𝔗₂) (hu : u.val = F.offset+(c+a)*F.period) :
    MidClock (divide h) 𝓓₇ u := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_⟩ <;> rw [hu]
  · exact F.before_block (divide_first h) le_rfl j
  · exact F.after_block (divide_second h) le_rfl j
  · exact F.before_block (divide_early h) (by omega) j
  · exact F.after_block (divide_late h) (by omega) j

end AH.Census.Group.Trio
