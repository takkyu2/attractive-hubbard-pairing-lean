module

public import Pairing.ListGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cubic two-point estimate requiring supply information only in the original closed distribution -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ} {marks : Ω → Finset I}
  {L : Plan Link.src Link.dst (pins3 a b) η J} {x : Ω → L.Out}

attribute [local instance] keys

structure Prices (η : ℝ) (K : ℕ) (H B : ℝ) (q : ℝ) (k : ℕ) : Prop where
  scale : Scale q k
  pins : 2*Low.price η H 0 ≤ 1/8
  stock : Low.price η H B ≤ penny K q ^ 2
  edge : 2*Low.price η B ((k:ℝ)+1+2) ≤ ticket q

theorem Plan.Samples.cubic [Fintype Ω] (h : L.Samples μ x Z) (hz : 0 < Z)
    (hp : Prices η K H B q k) (hl : Labels loc cost K)
    (hv : ∀ o, Sheltered loc cost (marks o) (L.need H (L.before (x o))))
    (hg : Grants μ marks 1 (fun i => (penny K q ^ cost i)^2))
    (hs : μ (fun o => bit (¬L.goodPins H (L.before (x o)))) ≤ 1/8) :
    Z ≤ 2178 * (L.openSum true + L.openSum false) := by
  have ht := L.openSum_nn true
  by_cases he : L.openSum false ≤ Z
  swap
  · linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (L.upper true) (L.upper false))
    (by norm_num : (0:ℝ) ≤ 2178))
  have hr := h.pins hz H
  have hp' := hp.pins
  have h₀ : 2*Low.price η B (k+(2:ℝ)) ≤ ticket q := by
    refine le_trans ?_ hp.edge
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have h₁ : 2*Low.price η B (((k+1:ℕ):ℝ)+2) ≤ ticket q := by
    push_cast; exact hp.edge
  exact Quotas.floor h.observed hz hp.scale (Quotas.combine_labels hl (singles n))
    (fun o => guarded (x o) (marks o) B (hv o))
    (h.grants hz hp.scale.pos.1 hp.stock hg) (by linarith)
    (h.bought hz h₀) (fun _ => L.reverse he h₁)

end AH.Label
