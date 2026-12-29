module

public import Pairing.PanelCost
public import Pairing.Reinsert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the determinant from the space-time footprint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

def charge (I : Type) [Fintype I] (t β : ℝ) (D : Finset (Fin N × X)) :=
  ((D.card * (2 * Fintype.card I + 1) : ℕ) : ℝ) * (dt N * β * t)

omit [AddCommGroup X] [Fintype X] [LinearOrder σ] in
theorem charge_union {D : σ → Finset (Fin N × X)} (S : Finset σ) {p : ℝ}
    (ht : 0 < t) (hb : 0 < β) (h : ∀ j, charge I t β (D j) ≤ p) :
    charge I t β (S.biUnion D) ≤ S.card * p := by
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  calc
    _ ≤ (↑((∑ j ∈ S, (D j).card) * (2 * Fintype.card I + 1) : ℕ)) * (dt N * β * t) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ card_biUnion_le))
        (by positivity)
    _ = ∑ j ∈ S, charge I t β (D j) := by rw [sum_mul,Nat.cast_sum,sum_mul]; rfl
    _ ≤ _ := (sum_le_sum (s := S) (fun j _ => h j)).trans_eq (by rw [sum_const,nsmul_eq_mul])

variable [Fintype σ] {r p : ℝ}

open GibbsTrace

theorem linked_bound {H : SqR (Grid (Depth N (width X I)) X)}
    (g : PrimaryChange A Λ H) (h : Tiled ℛ Λ A) (hd : Simple δ) (hi : isolated δ T A)
    (ht : 0 < t) (hb : 0 < β) (hr : 1 ≤ r) (hu : |μ+U/2| * r ≤ t)
    (hp : 0 ≤ p) (hs : 2 * (r*p) ≤ 1) (hv : ∀ s, Piece.regular r (pieces H A s))
    (hm : ∀ s, charge I t β (foot I T (A s)) ≤ p) :
    (pulled H A (backbone ℛ + H)).det ≠ 0 ∧
    |Real.log (pulled H A (backbone ℛ + H)).det -
      ∑ s, Real.log (pieces H A s).volume - drift P xs ys wt (calm Λ A)| ≤
      4 * r * (univ.filter (fun s => (P s).charged)).card * p +
        2 * p^2 * charge I t β (spread I T A univ) := by
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  have h₁ := cost h hd hi ht hb hr hu
  have h₂ (B : Finset E) {m : ℕ} (hc : B.card ≤ m) :
      ∑ i ∈ B, Wick.Clock.price P xs ys wt r i ≤ m * (dt N * β * t) := by
    refine (sum_le_sum (s := B) (fun i _ => h₁ i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  obtain ⟨hn,he⟩ := g.estimate h (timed δ t U μ β T) hr hp hs hv
    (fun s => (h₂ _ (outputs h s)).trans (hm s))
  refine ⟨hn,he.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  · let S := univ.filter fun s => (P s).charged
    have hv' : removed (impacted P xs) (enhanced P ys) (calm Λ A) wt r ≤
        2 * (S.card * p) := by
      have h₃ := h₂ _ (touched h)
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₃
      apply le_trans _ (h₃.trans (mul_le_mul_of_nonneg_left
        (charge_union (D := fun j => foot I T (A j)) S ht hb hm) (by positivity)))
      rw [removed,show univ \ calm Λ A = univ.filter (fun i => i ∉ calm Λ A)
        by ext; simp, sum_filter]
      exact le_of_eq (sum_congr rfl fun i _ => by
        by_cases hh : i ∈ calm Λ A <;> simp [hh,charge_eq])
    exact (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 2*r)).trans_eq (by unfold S; ring)
  refine (sum_le_sum (s := univ) fun i _ => mass_ge (impacted P xs) (enhanced P ys)
    wt r hr i |>.trans_eq (charge_eq i).symm).trans (h₂ _ ?_)
  rw [card_univ]
  exact size h

theorem bound (h : Tiled ℛ Λ A) (hd : Simple δ) (hi : isolated δ T A)
    (ht : 0 < t) (hb : 0 < β) (hr : 1 ≤ r) (hu : |μ+U/2| * r ≤ t)
    (hp : 0 ≤ p) (hs : 2 * (r*p) ≤ 1) (hv : ∀ s, Piece.regular r (P s))
    (hm : ∀ s, charge I t β (foot I T (A s)) ≤ p) (a : I) :
    (pulled Λ A (spacetime δ t U μ β a T)).det ≠ 0 ∧
    |Real.log (pulled Λ A (spacetime δ t U μ β a T)).det -
      ∑ s, Real.log (P s).volume - drift P xs ys wt (calm Λ A)| ≤
      4 * r * (univ.filter (fun s => (P s).charged)).card * p +
        2 * p^2 * charge I t β (spread I T A univ) := by
  rw [split_spacetime]
  exact linked_bound (H := Λ) (fun _ _ hn => (hn rfl).elim) h hd hi ht hb hr hu hp hs hv hm

end AH.Sweep.Panel
