module

public import Pairing.BandCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical cutoff defect is local on the observation grid -/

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

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

variable {S : Finset (Label m X)} {T' : Record X (side n)}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "W₀" => wall ℬ ℬ χ
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ

omit [Fintype X] in
theorem near_site {x y : X} (hn : neighbors δ x y) : separation g x y ≤ 1 := by
  simpa only [separation_self,zero_add] using space_lip g x y x hn.flip

theorem defect_eq (hd : ∀ u v, M₀ u v ≠ M₂ u v → χ u = 0) (u v : Point X I (side n)) :
    W₁ u v = W₀ u v + (χ u-χ v)*Λ u v := by
  have he : χ u * M₂ u v = χ u * M₀ u v := by
    by_cases h : M₀ u v = M₂ u v
    · rw [h]
    rw [hd _ _ h,zero_mul,zero_mul]
  rw [wall,Matrix.of_apply,he,split_spacetime,Matrix.add_apply,wall,Matrix.of_apply]; ring

include he hk

theorem defect_near (hd : ∀ u v, M₀ u v ≠ M₂ u v → χ u = 0) (hh : W₁ u v ≠ 0) :
    length g (π₀ u) (π₀ v) ≤ 1 := by
  rw [defect_eq hd] at hh
  by_cases hw : W₀ u v = 0
  · rw [hw,zero_add] at hh
    have hl := (mul_ne_zero_iff.mp hh).2
    have ht := (link_time hl).1
    simp only [length,labelAt,ht,sub_self,show rad (0 : Coord m) = 0 by simp [rad],add_zero]
    exact near_site g (near_pulse (L := 0) hl).1
  obtain ⟨ha,hb⟩ := fence_diff hw
  obtain ⟨hx,hs,_⟩ := off_time hb (fun he => ha (congrArg _ he))
  rw [length,labelAt,labelAt]
  simp only [hx,separation_self,zero_add]
  exact off_band he hk hs

theorem defect_cost (hd : ∀ u v, M₀ u v ≠ M₂ u v → χ u = 0)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hI : Fintype.card I ≤ 3) (z : Label m X) :
    rowBill W₁ π₀ z ≤ 2 + 7*(β*t/(side m:ℝ)) := by
  apply le_trans _ (add_le_add (fence_bill (S := S) (T := T) (I := I) he hk z)
    (line_bill (δ := δ) (T := T) he hk ht hβ hμ hI z))
  unfold rowBill
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  split
  · rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [defect_eq hd]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (fence_small ..)
  simp

end AH.Sweep.Beacon
