module

public import Pairing.PinFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An arbitrary first-row opening costs at most twice the physical pair numerator -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep
open GibbsTrace Wick Records Wire Wick.Clock Matrix

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    (δ : I → X) (t U μ β : ℝ) (i : I) {N n : ℕ}
    {r : Stamp N (width X I)} {v : Fin N} {T : Record X N} {x y : X}
local notation "𝓣" => (pinSlot X I v)
local notation "𝓐" => (spacetime δ t U μ β i)

def inserted (x y : X) (s : Stamp N (width X I)) (T : Record X N) :=
  Records.mass U β T * (𝓐 T).adjugate (s,x) (s,y)^2

local notation "𝔴" => (inserted δ t U μ β i x y)
local notation "𝓕" => (openFlip I v y)

theorem pin_bound (h₀ : ∀ R : Record X N, 0 ≤ Records.mass U β R)
    (hr : r = 0 ∨ ∃ w, r = tick (width X I) w)
    (h : r.val+1 = (𝓣).val) (hy : firstSite δ ≠ y) :
    ∑ T, 𝔴 𝓣 T ≤ 2*∑ T, 𝔴 r T := by
  have hp (R : Record X N) : 0 ≤ 𝔴 r R := mul_nonneg (h₀ R) (sq_nonneg _)
  have he : ∑ T, 𝔴 r (𝓕 T) = ∑ T, 𝔴 r T := Equiv.sum_comp 𝓕 (𝔴 r)
  rw [two_mul]
  refine le_trans (b := ∑ T, (𝔴 r T + 𝔴 r (𝓕 T))) (sum_le_sum ?_) ?_
  · intro T _
    rcases pin_either δ t U μ β i x hr h hy T with h₁|h₁
    · refine le_trans ?_ (le_add_of_nonneg_right (hp _))
      exact le_of_eq (by unfold inserted; rw [h₁])
    refine le_trans ?_ (le_add_of_nonneg_left (hp _))
    exact le_of_eq (by unfold inserted; rw [h₁,openFlip_mass])
  rw [sum_add_distrib,he]

theorem pin_total_bound (v : Fin (side n)) (x : X) (hy : firstSite δ ≠ y)
    (h₀ : ∀ R : Record X (side n), 0 ≤ Records.mass U β R) :
    ∑ T, inserted δ t U μ β i x y (pinSlot X I v) T ≤
      2*marked δ t U μ β i x y (side n) := by
  obtain ⟨r,hr,h⟩ := just_before (X := X) (I := I) v
  refine (pin_bound (x := x) δ t U μ β i h₀ hr h hy).trans (le_of_eq ?_)
  congr 1
  rcases hr with rfl|⟨w,rfl⟩
  · simp only [inserted,cofactor_identity,marked]
  exact at_interior_total _ _ _ _ _ _ _ _ _

end AH.Sweep
