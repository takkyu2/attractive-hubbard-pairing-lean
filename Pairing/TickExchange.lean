module

public import Pairing.TickPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The measured exchange for an ordered pair of sites in each bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

local notation "Δ" => duration b.indices (β*scale t U)

theorem ordered_exchange (I : Type) [Fintype I]
    (hb : Straight b) (hs : b.indices ⊆ S) (hf : frequent F c b Φ L)
    (hj : F j = c) (hk : F k = c) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hη : 0 < η)
    (hr : |dt (side n)*(β*U/2)*Renewal.power (hits b Φ j k) - b.len| < 3*η*b.len)
    (hl : |liveMass T b Φ j k t β h - Δ| < 6*η*Δ)
    {u : Bits J} (hu : readsWhenStill F c b Φ u) :
    |measured e I F c S T L j k t β b - (if u j = false ∧ u k = true then Δ else 0)| ≤
      6*η*Δ + endCharge n L t β + costBin F c b Φ (β*scale t U) := by
  have hp : 0 ≤ measured e I F c S T L j k t β b :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => strength_nn ..)
  have hd : 0 ≤ Δ := by unfold duration scale dt; positivity
  have hm : 0 ≤ η*Δ := mul_nonneg hη.le hd
  have he : 0 ≤ endCharge n L t β := by unfold endCharge; positivity
  have hv := measured_upper I hb hs hf hj hk ht hU hβ hr
  rw [costBin]
  by_cases hy : stays F c b Φ
  · rw [ite_eq_left hy,add_zero]
    have h₁ := hu hy j hj
    have h₂ := hu hy k hk
    split
    · rename_i hh
      rw [hh.1] at h₁
      rw [hh.2] at h₂
      have hh' := measured_lower (t := t) (β := β) I hb hs hf hj hk h h₁ h₂
      exact abs_le.mpr ⟨by linarith only [(abs_lt.mp hl).1,hh',he],by linarith only [hv,hm]⟩
    rename_i hh
    rw [sub_zero,abs_of_nonneg hp]
    exact (measured_zero I hb hs hf hj hk h₁ h₂ hh).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right hy]
  split <;> apply abs_le.mpr <;> constructor <;> linarith only [hd,hm,he,hv,hp]

end AH.Census.Group
