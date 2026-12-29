module

public import Pairing.MomentBand
import Mathlib.Tactic.Positivity

/-! # Converting a radius in active time to distance between observation labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

def labelAt (m k : ℕ) (z : Point X I (side n)) : Label m X := (bandOf m k z.1,z.2)

theorem age_phase (T : Record X (side n)) (z : Point X I (side n)) :
    age I T z ≤ stageAt z.1 + 1 ∧ stageAt z.1 ≤ age I T z + (occupiedSteps T).card := by
  rcases z with ⟨j,x⟩
  rcases stamp_cases j with rfl|⟨v,j,rfl⟩
  · simp [age,ageSet,stage_zero]
  change age I T (clock v j,x) ≤ stageAt (clock v j)+1 ∧
    stageAt (clock v j) ≤ age I T (clock v j,x) + _
  rw [stage_clock]
  constructor
  · rw [← Fin.card_Iic]
    refine card_le_card fun i hi => mem_Iic.mpr ?_
    obtain h|⟨h,_⟩ := stamp_lt.mp (mem_filter.mp hi).2.2
    · exact h.le
    exact h.le
  apply (age_stamp I T v x).2.trans (Nat.add_le_add_right (age_mono I T _) _)
  change clock v (start X I).castSucc ≤ clock v j
  apply le_of_not_gt
  rw [stamp_lt]
  rintro (h|⟨_,h⟩)
  · exact lt_irrefl _ h
  exact Nat.not_lt_zero _ h

theorem band_age (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L) (z w : Point X I (side n)) :
    rad (bandOf m k z.1 - bandOf m k w.1) ≤ elapsed (age I T z) (age I T w)/(8*L+1)+2 := by
  have hh (z w : Point X I (side n)) :
      stageAt z.1 / k ≤ stageAt w.1 / k + elapsed (age I T z) (age I T w)/(8*L+1)+2 := by
    have hk : 0 < k := by omega
    let r := elapsed (age I T z) (age I T w)/(8*L+1)
    have hv : elapsed (age I T z) (age I T w) < (r+1)*k :=
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < 8*L+1)).mp (Nat.lt_succ_self _)).trans_le
        (Nat.mul_le_mul_left _ hL)
    have hz := (age_phase T z).2
    have hw := (age_phase T w).1
    have hx : stageAt z.1 ≤ stageAt w.1+(r+2)*k := by
      rw [Nat.succ_mul (r+1)]
      unfold elapsed at hv
      omega
    have he := Nat.div_le_div_right (c := k) hx
    rwa [Nat.add_mul_div_right _ _ hk,← Nat.add_assoc] at he
  have aux {a c : ℕ} (hc : c ≤ a) : rad ((a:Coord m) - (c:Coord m)) ≤ a-c := by
    rw [← Nat.cast_sub hc]
    simpa [rad] using walk (0 : Coord m) (a-c)
  unfold bandOf
  rcases le_total (stageAt w.1/k) (stageAt z.1/k) with h|h
  · exact (aux h).trans (by have := hh z w; omega)
  rw [turn]
  refine (aux h).trans ?_
  have h' := hh w z
  rw [show elapsed (age I T w) (age I T z) = elapsed (age I T z) (age I T w)
    from Nat.add_comm ..] at h'
  omega

omit [Fintype X] in
theorem space_lip (z x y : X) (h : neighbors δ x y) :
    separation g z x ≤ separation g z y + 1 := by
  have he (j : Index X I) : separation g z (tail δ j) ≤ separation g z (head δ j)+1 ∧
      separation g z (head δ j) ≤ separation g z (tail δ j)+1 := by
    rcases j with ⟨⟨w,i⟩,_|_⟩|w
    · exact (separation_step g z w i).symm
    · exact separation_step g z w i
    exact ⟨Nat.le_succ _,Nat.le_succ _⟩
  rcases h with rfl|⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · omega
  · exact (he j).1
  exact (he j).2

theorem length_age (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L) (z w : Point X I (side n)) :
    length g (labelAt m k z) (labelAt m k w) ≤
      2*Panel.radius I T L (separation g z.2) z w + 2 := by
  have hh := band_age (m := m) hL ht w z
  rw [turn] at hh
  simp only [length,labelAt,Panel.radius]
  omega

end AH.Sweep.Beacon
