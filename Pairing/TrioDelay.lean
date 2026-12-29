module

public import Pairing.TrioAccuracy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Protect every cut with the physical long-gap scale at fixed coupling -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "δ₈" => (dt (side n)*τ)
local notation "ϱ₀" => (τ/(side m:ℝ))
local notation "𝒱₀" => (denom q W)

def collar (a : ℕ) := (a+3)*20

theorem lag_bound {x : ℝ} (hn : normalized n x Y τ) (hg : GapScales x Y L h) :
    (L:ℝ)*δ₈ ≤ 12/Y^199 := by
  have hy := zero_lt_one.trans_le hg.wide
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hy
  rw [mul_assoc _ (Y^199),← pow_succ,mul_assoc (L:ℝ),show δ₈*Y^200 = 4*x from hn]
  linarith only [hg.hi]

theorem reserve_le (hl : 0 < L) (a : ℕ) :
    3*L < collar a*L ∧ 2*Panel.reserve L a ≤ collar a*L := by
  have hh := Nat.mul_le_mul_left (a+2) (by omega : 8*L+1 ≤ 9*L)
  unfold collar Panel.reserve
  rw [show (a+3)*20*L = 20*(a*L)+60*L by ring]
  rw [show (a+2)*(9*L) = 9*(a*L)+18*L by ring] at hh
  omega

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.guards {x : ℝ} (ht : 0 < τ) (hl : 1 ≤ ϱ₀)
    (hn : normalized n x Y τ) (hg : GapScales x Y L h)
    (hy : 12*collar a*𝒱₀ ≤ Y^199) : 3*L < F.edge ∧ 2*Panel.reserve L a ≤ k := by
  have hy₀ := zero_lt_one.trans_le hg.wide
  have hd : 0 < δ₈ := by unfold dt; positivity
  have hp : 0 < (𝒱₀:ℝ) := Nat.cast_pos.mpr z.counts.denom_pos
  have hb : collar a*L ≤ F.edge := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hd
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (collar a:ℝ)*𝒱₀*((L:ℝ)*δ₈) := by rw [Nat.cast_mul]; ring
      _ ≤ (collar a:ℝ)*𝒱₀*(12/Y^199) :=
        mul_le_mul_of_nonneg_left (lag_bound hn hg) (by positivity)
      _ ≤ 1 := by rw [← mul_div_assoc,div_le_one (by positivity)]; linarith only [hy]
      _ ≤ ϱ₀ := hl
      _ = _ := by rw [← z.unit (τ := τ),z.divide,Nat.cast_mul,mul_assoc]
  have he := reserve_le (by have := hg.fits; omega : 0 < L) a
  exact ⟨he.1.trans_le hb,he.2.trans (hb.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans z.short_edge))⟩

end AH.Census.Group.Trio
