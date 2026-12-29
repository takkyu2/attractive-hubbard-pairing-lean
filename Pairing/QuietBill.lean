module

public import Pairing.QuietDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed static loss of an arbitrary collection of occupied paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {κ : Type} [Fintype κ] [Fintype σ] {E : Finset σ} {l r : κ → σ}
open Wick.Clock.Strands

local notation "V" => retained (I := I) (N := N) A E
local notation "W" => marks A E r
local notation "s₁" => lastSpan A r
local notation "d₁" => firstSpan A l
local notation "T₂" => toggle W T
local notation "C" => Rewire.blocks A (finePins I T₂) V s₁ d₁

def removedTime (I : Type) [Fintype I] (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (E : Finset σ) :=
  ∑ z ∈ E, diagonalTime I T (A z)

def removedContact (δ : I → X) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (E : Finset σ) :=
  ∑ z ∈ E, ∑ j, contact δ T (A j) (A z)

private theorem balance {d e x y a b x' y' : ℝ}
    (hd : d ≤ 0) (he : 0 ≤ e) (hx : x' ≤ x) (hy : y ≤ y') :
    2*((d*(a+x) + e/2*(b+y)) - (d*x' + e/2*y')) ≤ 2*d*a + e*b := by
  linarith only [mul_le_mul_of_nonpos_left hx hd,mul_le_mul_of_nonneg_left hy he]

theorem static_bound (g : Tiled ℛ Λ A) (w : Strands A E l r) (hβ : 0 ≤ β)
    (hμ : μ+U/2 ≤ 0) :
    2*(mainCost δ t U μ β T A - mainCost δ t U μ β T₂ C) ≤
      2 * (dt N*β*(μ+U/2)) * removedTime I T A E + (dt N*β*t)^2 * removedContact δ T A E := by
  have hi : Function.Injective A := by
    intro i j he
    exact g.unique_leg (A i).leg_lower (by rw [← he]; exact (A i).leg_lower)
  have hj := (w.assembled g).inj g
  have ht := remaining_time (T := T) hi hj (fun _ ha => w.remaining g ha)
  have hc := remaining_contact (δ := δ) (T := T) hi hj (fun _ hn => w.untouched g hn) w.live
  have h := toggle_clock W T
  have su (f : σ → ℝ) :
      ∑ j, f j = ∑ j ∈ E, f j + ∑ j ∈ univ.filter (fun i => i ∉ E), f j := by
    simpa only [filter_mem_eq_inter,univ_inter] using
      (sum_filter_add_sum_filter_not univ (fun i => i ∈ E) f).symm
  have hd := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ dt N by unfold dt; positivity) hβ) hμ
  unfold mainCost removedTime removedContact
  simp only [← same_diagonal h,← same_contact h]
  rw [sum_comm (f := fun j z => contact δ T (A j) (A z)),
    sum_comm (f := fun j z => contact δ T (C j) (C z)),
    su (fun z => diagonalTime I T (A z)),su (fun z => ∑ j, contact δ T (A j) (A z))]
  exact balance hd (sq_nonneg _) ht hc

end AH.Sweep.Panel
