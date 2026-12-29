module

public import Pairing.TickPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-site diagonal contribution in a bin -/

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

variable {τ y : ℝ}

omit [Fintype X] [AddCommGroup X] in
theorem pins_le (hg : GapScales (dt (side n)*(β*U/2)) y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/y) (hc : η ≤ 1) :
    (occupiedSteps T).card ≤ L := by
  have hy := zero_lt_one.trans_le hg.wide
  have hh : η/y ≤ 1 := (div_le_one hy).mpr (hc.trans hg.wide)
  have he : ((occupiedSteps T).card:ℝ) ≤ L := by
    apply le_of_mul_le_mul_left _ hg.pos
    unfold Sweep.lost at hl
    linarith only [hg.lo,hg.wide,hl,hh]
  exact_mod_cast he

def measuredDensity (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (j : J) (τ : ℝ) (b : Bin n) :=
  (∑ v ∈ b.indices, liveAt e I F c S T L j v) * (dt (side n)*τ)

omit [Fintype X] [AddCommGroup X] in
theorem off_pins (v : Coord n) (hv : v ∉ (occupiedSteps T).image (Wire.zIndex n)) :
    tape T v = none := by
  by_contra he
  exact hv (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,Equiv.apply_symm_apply _ _⟩)

variable (I) (hb : Straight b) (hs : b.indices ⊆ S) (hf : frequent F c b (projected e S T) L)
  (hj : F j = c)
include hb hs hf hj

theorem density_one (hp : (occupiedSteps T).card ≤ L) (hτ : 0 ≤ τ)
    {u : Bits J} (hu : readsWhenStill F c b Φ u) :
    |measuredDensity e I F c S T L j τ b - (if u j then duration b.indices τ else 0)| ≤
       6*L * (dt (side n)*τ) + costBin F c b Φ τ := by
  let f := liveAt e I F c S T L j
  let r : ℝ := if u j then 1 else 0
  let D' := b.guards L ∪ (occupiedSteps T).image (Wire.zIndex n)
  have hr : 0 ≤ r ∧ r ≤ 1 := by unfold r; split <;> simp
  have hh (v) : 0 ≤ f v ∧ f v ≤ 1 := liveAt_range ..
  have he (v) : |f v-r| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [(hh v).1,(hh v).2,hr.1,hr.2])
  have hx : 0 ≤ dt (side n)*τ := by unfold dt; positivity
  have hz : (if u j then duration b.indices τ else 0) =
      (∑ _v ∈ b.indices, r) * (dt (side n)*τ) := by
    unfold r duration; cases hv : u j <;> simp [mul_assoc]
  rw [measuredDensity,hz,← sub_mul,abs_mul,abs_of_nonneg hx,← sum_sub_distrib,costBin]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hx)
  split
  · rename_i hst
    have hd : D'.card ≤ 6*L := by
      apply (card_union_le ..).trans
      have := b.guards_le L
      have h₁ : ((occupiedSteps T).image (Wire.zIndex n)).card ≤ L := card_image_le.trans hp
      omega
    have hu' := hu hst j hj
    have ht : ∑ v ∈ b.indices, |f v-r| ≤ 6*L := by
      have ha := outside_sum b.indices D' zero_le_one he (g := fun _ => 0)
        (fun _ => le_rfl) (fun v hv hg => by
          rw [mem_union,not_or] at hg
          rw [show f v = r from live_match hb hs hf hj I hu' hv hg.1 (off_pins v hg.2)]
          simp)
      simp only [sum_const_zero,zero_add,mul_one] at ha
      exact ha.trans (by exact_mod_cast hd)
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right ht hx
  have ht : ∑ v ∈ b.indices, |f v-r| ≤ b.indices.card :=
    (sum_le_sum (s := b.indices) fun v _ => he v).trans_eq (by simp)
  rw [duration,mul_assoc (b.indices.card:ℝ)]
  exact (mul_le_mul_of_nonneg_right ht hx).trans (le_add_of_nonneg_left (by positivity))

end AH.Census.Group
