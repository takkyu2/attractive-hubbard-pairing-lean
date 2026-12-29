module

public import Pairing.MeshAccess
public import Pairing.PinAge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The band of a fine time, including the antiperiodic seam -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

def stageAt (u : Stamp N a) := (u.val-1)/(a+1)
def bandOf (m k : ℕ) (u : Stamp N a) : Coord m := ↑(stageAt u/k)

theorem stage_clock (v : Fin N) (j : Fin (a+1)) : stageAt (clock v j) = v.val := by
  simp only [stageAt,clock,Fin.val_succ,finProdFinEquiv_apply_val,Nat.add_sub_cancel]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt j.isLt,zero_add]

theorem stage_zero : stageAt (0 : Stamp N a) = 0 := by simp [stageAt]

theorem stage_cap (hN : 0 < N) (u : Stamp N a) : stageAt u < N := by
  rcases stamp_cases u with rfl|⟨v,j,rfl⟩
  · rwa [stage_zero]
  rw [stage_clock]
  exact v.isLt

variable (he : side n = side m*k) (hk : 0 < k)
include he hk

theorem band_val (u : Stamp (side n) a) : (bandOf m k u).val = stageAt u/k := by
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul hk,← he]
  exact stage_cap (by unfold side; omega) u

theorem band_in (v : Fin (side n)) (j : Fin (a+1)) :
    v ∈ band n k (bandOf m k (clock v j)) := by
  rw [band,mem_filter,band_val he hk,stage_clock]
  exact ⟨mem_univ _,Nat.div_mul_le_self ..,by
    rw [← Nat.succ_mul]; exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)⟩

variable {u v : Stamp (side n) a}

theorem at_boundary (hs : u.val+1 = v.val)
    (hd : bandOf m k u ≠ bandOf m k v) :
    u.val = ((bandOf m k u).val+1)*k*(a+1) := by
  have h₀ : (bandOf m k u).val < (bandOf m k v).val := by
    refine lt_of_le_of_ne ?_ (fun h => hd (ZMod.val_injective _ h))
    rw [band_val he hk,band_val he hk]
    exact Nat.div_le_div_right (Nat.div_le_div_right (Nat.sub_le_sub_right (by omega) _))
  have h₁ : stageAt u < ((bandOf m k u).val+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (by rw [band_val he hk]; omega)
  have h₂ : ((bandOf m k u).val+1)*k ≤ stageAt v :=
    (Nat.le_div_iff_mul_le hk).mp (by rw [← band_val he hk]; exact h₀)
  have h₃ := (Nat.div_lt_iff_lt_mul (by omega : 0 < a+1)).mp h₁
  have h₄ := (Nat.le_div_iff_mul_le (by omega : 0 < a+1)).mp h₂
  omega

omit he hk in
theorem band_step (hs : u.val+1 = v.val) :
    rad (bandOf m k u - bandOf m k v) ≤ 1 := by
  by_cases hk : 0 < k
  · have hh : stageAt u ≤ stageAt v := Nat.div_le_div_right (Nat.sub_le_sub_right (by omega) _)
    have h₁ : stageAt v ≤ stageAt u + 1 := by
      have h₁ := Nat.div_le_div_right (c := a+1)
        (show v.val-1 ≤ u.val-1+(a+1) by omega)
      rwa [Nat.add_div_right _ (by omega)] at h₁
    have h₂ := Nat.div_le_div_right (c := k) (show stageAt v ≤ stageAt u+k by omega)
    rw [Nat.add_div_right _ hk] at h₂
    have h₃ := Nat.div_le_div_right (c := k) hh
    rcases (show stageAt v/k = stageAt u/k ∨ stageAt v/k = stageAt u/k+1 by omega) with h|h
    · simp [bandOf,h,rad]
    rw [turn,bandOf,bandOf,h,Nat.cast_succ,add_sub_cancel_left]
    simpa [rad] using walk (0 : Coord m) 1
  have he : k = 0 := by omega
  simp [bandOf,he,rad]

theorem wrap :
    rad (bandOf m k (Fin.last (Depth (side n) a)) -
      bandOf m k (0 : Stamp (side n) a)) ≤ 1 := by
  have he' : 0 < side m := by unfold side; omega
  have step₁ : stageAt (Fin.last (Depth (side n) a)) = side n - 1 := by
    have hN : 0 < side n := by unfold side; omega
    unfold stageAt
    rw [Fin.val_last,Depth,show side n*(a+1)-1 = (side n-1)*(a+1)+a by
      rw [Nat.sub_mul,Nat.one_mul]; have := Nat.mul_le_mul_right (a+1) hN; omega,
      Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
  have step₂ : (side n - 1) / k = side m - 1 := by
    have h := Nat.mul_le_mul_right k he'
    rw [he,show side m*k-1 = k-1+(side m-1)*k by rw [Nat.sub_mul,Nat.one_mul]; omega,
      Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt (by omega),zero_add]
  rw [bandOf,bandOf,step₁,step₂,stage_zero,Nat.zero_div,Nat.cast_zero,sub_zero,
    rad,ZMod.val_natCast_of_lt (by omega)]
  omega

end AH.Sweep.Beacon
