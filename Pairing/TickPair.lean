module

public import Pairing.MeterSum
public import Pairing.ReadMeter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimating the total return contribution of one ordered edge in a bin -/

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

def measured (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (j k : J) (t β : ℝ) (b : Bin n) :=
  (dt (side n)*β*t)^2 * ∑ v ∈ b.indices, strength e I F c S T L j k v

def endCharge (n L : ℕ) (t β : ℝ) := 20 * (L * (dt (side n)*β*t))^2

def costBin (F : J → C) (c : C) (b : Bin n) (R : Tape n J) (τ : ℝ) : ℝ :=
  if stays F c b R then 0 else duration b.indices τ

def readsWhenStill (F : J → C) (c : C) (b : Bin n) (R : Tape n J) (u : Bits J) :=
  stays F c b R → ∀ j, F j = c → constantPin b R j (u j)

local notation "Δ" => duration b.indices (β*scale t U)
local notation "𝓡" => measured e I F c S T L j k t β b

variable (I) (hb : Straight b) (hs : b.indices ⊆ S) (hf : frequent F c b (projected e S T) L)
  (hj : F j = c) (hk : F k = c)

theorem end_correct {G : Coord n → ℝ} (hg : ∀ v, 0 ≤ G v)
    (hu : ∀ v ∈ b.indices, v ∉ b.guards L → strength e I F c S T L j k v ≤ G v) :
    𝓡 ≤ (dt (side n)*β*t)^2*(∑ v ∈ b.indices, G v) + endCharge n L t β := by
  have hh := outside_sum b.indices (b.guards L) (by positivity : 0 ≤ 4*(L:ℝ))
    (strength_cap (I := I) (e := e) (F := F) (c := c) (S := S) (T := T) (L := L) (j := j) (k := k)) hg hu
  have h₀ : ((b.guards L).card:ℝ) ≤ 5*L := by exact_mod_cast b.guards_le L
  rw [measured]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
  rw [mul_add]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 4*(L:ℝ)))
    (sq_nonneg _)).trans_eq (by unfold endCharge; ring)

include hb hs hf hj hk

theorem measured_upper (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hr : |dt (side n)*(β*U/2)*Renewal.power (hits b Φ j k) - b.len| < 3*η*b.len) :
    𝓡 ≤ (1+3*η)*Δ + endCharge n L t β := by
  exact (end_correct I (meter_nn T b Φ j k 0)
    (fun _ hv hg => upper_meter hb hs hf hj hk I hv hg)).trans
      (add_le_add (meter_up ht hU hβ hf hj hk hr T 0) le_rfl)

theorem measured_zero (hu : constantPin b Φ j p) (hw : constantPin b Φ k q)
    (he : ¬(p = false ∧ q = true)) :
    𝓡 ≤ endCharge n L t β := by
  simpa using end_correct (t := t) (β := β) I (G := fun _ => 0)
    (fun _ => le_rfl) (fun _ hv hg => (zero_meter hb hs hf hj hk I hv hg hu hw he).le)

theorem measured_lower (h : ℕ) (hu : constantPin b Φ j false) (hw : constantPin b Φ k true) :
    liveMass T b Φ j k t β h ≤ 𝓡 := by
  rw [← meter_total,measured]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => lower_meter hb hs hf hj hk I h hu hw v)
    (sq_nonneg _)

end AH.Census.Group
