module

public import Pairing.SizeRare
public import Pairing.FanMeet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Unconditioned motion test on an actual half interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)

variable {j k : ℕ}
local notation "b₇" => tail I a₇ q₇ R₇

open Stopping
local notation "p₁" => (0 : I → ℝ)
local notation "r₁" => (fun _ : Dir I => (1:ℝ))
local notation "h₁" => Real.exp (-(60*x₀))
local notation "t₁" => ((24*σ^2+4*d₀)*h₁)
local notation "f₁" => preparedBoth Γ₇ d u a₇ R₇

theorem Broad.tiny (h : Broad I m σ D) (hm : 62 ≤ x₀) :
    b₇ ≤ 2*d₀*h₁ := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2*d₀)
  have hh := h.pos
  have he : q₇*R₇-2*q₇^2*a₇ = x₀^2-2 := by field_simp
  rw [he,Real.exp_le_exp]
  nlinarith only [hm]

theorem untrained (h : Broad I m σ D) (hm : 62 ≤ x₀)
    (hu : ∀ b, 0 ≤ u b) (hc : ∀ b, u b ≤ 1)
    (ht : (∑ b, u b) ≤ 4*σ^2) (hd : Function.Injective d) :
    restricted r₁ u (fun w => ¬trained Γ₇ d u a₇ R₇ w) ≤
      12*σ^2*h₁+2*d₀*h₁ := by
  have hp (i : I) : |p₁ i| ≤ 1/2 := by simp
  have hf : Feasible u p₁ Γ₇ := by
    refine ⟨ht.trans_lt regime_long,by simp only [regime]; positivity,
      regime_unit,regime_gap,threshold_nn I,?_⟩
    intros; simp
  have hw := h.pos
  have hq : q₇ ≤ 1 := (div_le_one hw).mpr (by linarith only [h.low])
  have hh (i : I) : 2*a₇*|p₁ i| ≤ R₇ := by simp; positivity
  rw [← zero_drift]
  refine le_trans ?_ (add_le_add
    ((steady_tail hp hu hc hd hf).trans (motion_decay h.window))
    ((wide hp (by positivity) hq hu (early_order (cuts_ordered d) u a₇)
      (fun _ hS => (mem_filter.mp hS).2) R₇).trans (h.tiny hm)))
  exact union_pair (drift_nn hp) hu fun w hn =>
    or_iff_not_imp_left.mpr (fun h₀ => by
      by_contra hl
      exact hn ⟨not_not.mp h₀,gentle_of_center hu hh hl⟩)

theorem unprepared (h : Broad I m σ D) (hm : 62 ≤ x₀)
    (hu : ∀ b, 0 ≤ u b) (hc : ∀ b, u b ≤ 1)
    (ht : (∑ b, u b) ≤ 4*σ^2) (hd : Function.Injective d) :
    restricted r₁ u (fun w => ¬f₁ w) ≤ t₁ := by
  refine le_trans ?_ (le_of_eq (show
    12*σ^2*h₁+2*d₀*h₁+(12*σ^2*h₁+2*d₀*h₁) = t₁ by ring))
  apply le_trans _ (add_le_add (untrained h hm hu hc ht hd)
    (untrained h hm hu hc ht (opposite_inj hd)))
  exact union_pair (fun _ => zero_le_one) hu fun w hw =>
    or_iff_not_imp_left.mpr (fun h₀ h₂ => hw ⟨not_not.mp h₀,h₂⟩)

end AH.Census.Group.Heat.Motion
