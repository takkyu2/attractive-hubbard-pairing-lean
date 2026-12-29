module

public import Pairing.TurnClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Disjoint initial segments and the cost of leaving a small starting ball -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)
local notation "κ₀" => clash z₀ v δ

local notation "b₁" => early (cuts d) u a
local notation "b₂" => watch d u a
local notation "p₁" => drift p
local notation "u₂" => (fun w => hit b₂ (encounter κ₀ δ) w)
variable {D E F G : ℝ}

def gentle (d : B → ℕ) (u : B → ℝ) (a R : ℝ) (w : Word B I) :=
  ∀ S ∈ early (cuts d) u a, ∀ i, |(lifted S w i:ℝ)| ≤ 2*R

def spacedStart (d : B → ℕ) (u : B → ℝ) (a R : ℝ) :=
  ∀ j, 4*(Fintype.card I:ℝ)*R < (mileage g (z₀ j):ℝ) ∧ gentle d u a R (v j)

omit [Fintype I] in
theorem gentle_of_center (hu : ∀ b, 0 ≤ u b) (hp : ∀ i, 2*a*|p i| ≤ R)
    (hw : ¬leaves b₁ p u R w) : gentle d u a R w := by
  intro S hS i
  have hi : |dev p u S w i| < R := lt_of_not_ge (fun he => hw ⟨S,hS,i,he⟩)
  have ht : 0 ≤ elapsed u S := sum_nonneg fun _ _ => hu _
  have hm : |2*elapsed u S*p i| ≤ R := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mem_filter.mp hS).2 (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)).trans (hp i)
  unfold dev at hi
  linarith only [hi,hm,abs_sub_abs_le_abs_sub (lifted S w i:ℝ) (2*elapsed u S*p i)]

include g in
theorem gentle_tail (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (he : 2*σ^2 ≤ Θ-a) (hp' : ∀ i, 2*a*|p i| ≤ R) (y : X) :
    restricted p₁ u (fun w => ¬gentle d u a R w ∧ dest δ w = y) ≤
      tail I a q R * (8/σ)^d₁ := by
  apply le_trans _ (wide_end g hp hq hq' hu hl hs hL (early_order (cuts_ordered d) u a)
    (fun _ h => (mem_filter.mp h).2) he R y)
  exact restricted_le (drift_nn hp) hu fun w h =>
    ⟨Classical.byContradiction fun hn => h.1 (gentle_of_center hu hp' hn),h.2⟩

theorem gentle_miles (hw : gentle d u a R w) (h : S ∈ b₁) :
    (mileage g (walked δ S w):ℝ) ≤ d₀ * (2*R) := by
  rw [mileage,Nat.cast_sum]
  exact (sum_le_sum fun i _ => (lifted_site g _ _ i).trans (hw S h i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

omit [Fintype J] in
theorem misses_of_watch (hz : spacedStart g z₀ v d u a R)
    (hw : gentle d u a R w) (he : ¬u₂ w) : misses z₀ v δ d u w := by
  intro S hS ht h
  by_cases ha : a ≤ elapsed u S
  · exact he ⟨S,mem_filter.mpr ⟨hS,ha,ht⟩,h⟩
  obtain ⟨j,hj⟩ := h
  have hb : S ∈ b₁ := mem_filter.mpr ⟨hS,le_of_not_ge ha⟩
  have hm := miles_plus g (walked δ S w) (-walked δ S (v j))
  rw [← hj,add_neg_cancel_right,miles_neg] at hm
  have hc := (Nat.cast_le (α := ℝ)).mpr hm
  rw [Nat.cast_add,hj] at hc
  linarith only [hc,(hz j).1,gentle_miles g hw hb,gentle_miles g (hz j).2 hb]

end AH.Census.Group.Heat.Motion
