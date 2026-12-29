module

public import Pairing.Cluster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The log weight of a regular interior in finite time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {σ α : Type} [Fintype σ] [LinearOrder σ] [Fintype α] [LinearOrder α]
  (P : σ → Piece) (x y : α → Ports P) (w : α → ℝ)

def impacted := univ.filter fun i => (P (x i).1).shortage (x i).2
def enhanced := univ.filter fun i => (P (y i).1).excess (y i).2
def price (r : ℝ) := mass (impacted P x) (enhanced P y) r w
def portsAt (s : σ) := univ.filter fun i => (y i).1 = s
def interior := insertHops (basic P) x y w
def drift (S : Finset α) :=
  terms S (fun i => (x i).1) (fun i => (y i).1) (fun s => (P s).full) w

variable (S : Finset α) {r p : ℝ}

structure Ordered (S : Finset α) (r p : ℝ) : Prop where
  large : 1 ≤ r
  pos : 0 ≤ p
  small : 2 * (r*p) ≤ 1
  pieces : ∀ s, Piece.regular r (P s)
  internal : ∀ i, (P (y i).1).internal (y i).2
  time : ∀ i ∈ S, ∀ j ∈ S, sync P (x i) (y j) (i ≤ j)
  localMass : ∀ s, ∑ j ∈ portsAt P y s, price P x y w r j ≤ p

local notation "K" => links (basic P) x y

theorem loaded (h : Ordered P x y w S r p) (i : α) :
    ∑ j ∈ reachable K i, price P x y w r j ≤ p := by
  refine le_trans ?_ (h.localMass (x i).1)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
    (abs_nonneg _).trans (mass_ge _ _ w r h.large j))
  intro j hj
  rw [portsAt,mem_filter]
  refine ⟨mem_univ _,?_⟩
  by_contra hn
  exact (mem_filter.mp hj).2 (cross_zero P h.pieces (x i) (y j) (Ne.symm hn))

theorem ordered_log (h : Ordered P x y w S r p) :
    (interior P x y w).det ≠ 0 ∧
    |Real.log (interior P x y w).det - ∑ s, Real.log (P s).volume - drift P x y w S| ≤
      2*r*removed (impacted P x) (enhanced P y) S w r + 2*p^2 * ∑ j, |w j| := by
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      K i j = line (fun k => (x k).1) (fun k => (y k).1) (fun s => (P s).full) i j :=
    cross_line P h.pieces (x i) (y j) (i ≤ j) (h.time _ hi _ hj)
  have hk (i j) : |K i j| ≤ if i ∈ impacted P x ∧ j ∈ enhanced P y then r^2 else 1 := by
    simp only [links,Matrix.submatrix_apply,impacted,enhanced,mem_filter,mem_univ,true_and]
    exact cross_bound P h.pieces h.large _ _ (h.internal j)
  obtain ⟨hn,hb⟩ := separated_log _ _ S K w r p h.large h.pos h.small hk
    (line_le _ _ _ _ K he) (loaded P x y w S h)
  have hz := basic_nz P h.pieces
  have hd : (interior P x y w).det = (basic P).det * (1 + K * diagonal w).det :=
    insert_det _ _ _ _ hz
  rw [hd,Real.log_mul hz hn]
  refine ⟨mul_ne_zero hz hn,?_⟩
  have hl : Real.log (basic P).det = ∑ s, Real.log (P s).volume := by
    rw [← Real.log_abs,basic_abs P h.pieces,Real.log_prod (fun s _ => (Piece.abs_det (h.pieces s)).2.ne')]
  rw [hl,add_sub_cancel_left,drift,← backtrack _ _ _ _ w K he,sub_sub_eq_add_sub]
  rw [add_sub_right_comm]
  exact hb

end AH.Wick.Clock
