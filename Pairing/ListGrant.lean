module

public import Pairing.ListGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three simultaneous subset estimates in the units used by the cubic path law -/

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

local instance keys (P : Plan u v p η J) : Fintype P.Key := by
  unfold Plan.Key
  infer_instance

omit [Fintype I] in
theorem Plan.Samples.grants (h : L.Samples μ x Z) (hz : 0 < Z) (hq : 0 < q)
    (hs : Low.price η H B ≤ penny K q ^ 2)
    (hg : Grants μ marks 1 (fun i => (penny K q ^ cost i)^2)) :
    Grants μ (fun o => (marks o).disjSum (L.extra H B (x o))) 1
      (outsidePrice (K+1) (q^2) (Sum.elim cost (fun _ => 1))) := by
  have hp : 0 < penny K q := toll_pos _ _ (by positivity)
  have he : Grants μ (fun o => L.extra H B (x o)) 1 (fun _ => penny K q ^ 2) := by
    intro R
    rw [one_mul,prod_const]
    exact (h.extra hz H B R).trans (pow_le_pow_left₀ (Real.exp_pos _).le hs _)
  have ht := Quotas.combine (fun i => pow_nonneg hp.le (cost i))
    (fun _ : Cell n => hp.le) hg he
  have hh : outsidePrice (K+1) (q^2) (Sum.elim cost (fun _ : Cell n => 1)) =
      Sum.elim (fun i => penny K q ^ cost i) (fun _ => penny K q) := by
    funext i
    rcases i with i|c
    · rfl
    exact pow_one _
  rwa [hh]

/-- Supply the price explicitly. Inferring the constant by reduction
can expose the large powers in the geometric bound during kernel replay. -/
theorem ticket_product (R : Finset (Link n)) (q : ℝ) :
    (∏ e ∈ R, insidePrice (7^4) (q^2) e) = ticket q ^ R.card :=
  prod_const (ticket q)

theorem Plan.Samples.bought (h : L.Samples μ x Z) (hz : 0 < Z)
    (ht : 2*Low.price η B (k+(2:ℝ)) ≤ ticket q) :
    Quotas.bought L.book L.pinned (L.roads B) none k q Z := by
  intro R
  refine (h.closed_tail hz B 2 k R).trans ?_
  rw [ticket_product]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (Real.exp_pos _).le) ht _) hz.le

theorem Plan.reverse (h : L.openSum false ≤ Z)
    (ht : 2*Low.price η B (k+(2:ℝ)) ≤ ticket q) :
    Quotas.bought L.book L.pinned (L.roads B) (some false) k q Z := by
  intro R
  refine (L.open_tail false B 2 k R).trans ?_
  rw [ticket_product]
  push_cast
  have hp := L.openSum_nn false
  have hn : 0 ≤ 2*Low.price η B (k+(2:ℝ)) := mul_nonneg (by norm_num) (Real.exp_pos _).le
  exact mul_le_mul h (pow_le_pow_left₀ hn ht _) (pow_nonneg hn _) (hp.trans h)

end AH.Label
