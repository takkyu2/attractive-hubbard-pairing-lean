module

public import Pairing.TrioSpan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real time charge and even cut distance for arbitrary pairs of periods -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "N₇" => side n

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "δ₇" => (dt N₇*τ)
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

theorem span_time (h : i ≤ j) :
    partTime 𝓓₇ (between i j) τ =
      (((ζ₇).val:ℝ)-(ξ₇).val + 2*F.edge)*δ₇ := by
  rw [F.amount]
  have hh : ((j.val+1-i.val:ℕ):ℝ)*F.period+(ξ₇).val = (ζ₇).val+2*F.edge := by
    exact_mod_cast F.extra h
  exact congrArg (fun r : ℝ => r*δ₇) (by linarith only [hh])

theorem part_bound (h : i ≤ j) {R : ℝ} (hr : (2*F.edge+(L:ℝ))*δ₇ ≤ R) :
    partTime 𝓓₇ (between i j) τ ≤ (((ζ₇).val:ℝ)-(ξ₇).val-L)*δ₇+R := by
  rw [F.span_time h]
  linarith only [hr]

def ratio (i j : Fin p) :=
  (((((F.cut j true).val-(F.cut i false).val)/2:ℕ):ℝ) / side n)

theorem gap (h : i ≤ j) :
    (ζ₇).val = (ξ₇).val + 2*short (F.ratio i j) N₇ := by
  have hn : (side n:ℝ) ≠ 0 := by positivity
  rw [short,ratio,div_mul_cancel₀ _ hn,Nat.floor_natCast]
  have he := F.extra h
  have hh : i.val < j.val+1 := by omega
  have hd := F.across h
  rw [period,Nat.mul_add,Nat.mul_left_comm _ 4,Nat.mul_left_comm _ 2] at he
  omega

end AH.Census.Group.Trio
