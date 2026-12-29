module

public import Pairing.HiveCap
import Mathlib.Tactic.Positivity

/-! # Joint factorial moment of all records with contributing seeds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {Y P V : C → Finset X}
    {S B : C → Finset (Label m X)}
    {a₁ a₂ z₀ : Fin (side n)} {p : C → X → ℝ}
    {E E' : Finset (Record X (side n))} {φ : C → X → Record X (side n) → ℝ}
    {θ r q A : ℝ} {s : C → ℝ} {d : ℕ} [NeZero d]
local notation "𝓦" => original δ t U μ β i
local notation "Z₀" => Z δ t U μ β

open Census.Group.Excess Census.Group.Heat

theorem Paid.nn {S B : Finset (Label m X)} {V : Finset X} {κ : Type} [Fintype κ]
    {v w' : κ → Fin (side n)} {x y : κ → X} {g : Record X (side n) → ℝ} {u : ℝ}
    (h : Paid δ t U μ β H i G M K L a k D R S B V v w' x y g u) (T) : 0 ≤ g T := by
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  exact (h T).1

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    (hs : ∀ c, 0 ≤ s c) (hp : ∀ c j, 0 ≤ p c j)
    (hc : ∀ T ∈ E, ∀ c, capped G (Y c) z₀ d A T)
include b hg hd hy hsep hgap ht hf hs hp hc

set_option maxHeartbeats 900000 in
theorem Bounds.factorial
    (ho : ∀ T ∈ E, ∀ c, ∀ j ∈ Y c, φ c j T ≠ 0 → Wick.Clock.onSpan (finePins I T) (pinSlot X I z₀) j)
    (h : ∀ c, Factorial δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ E (φ c) q (s c) (p c))
    (hP : ∀ c, P c ⊆ Y c) (hl : present E φ P) :
    records 𝓦 E φ P ≤ (3*Z₀*(∏ c, s c)) * ∏ c, ∏ j ∈ P c, r * p c j := by
  let l := Fintype.card (Σ c, ↥(P c))
  let e : Fin l ≃ (Σ c, ↥(P c)) := (Fintype.equivFin _).symm
  let o : Fin l ↪ X := ⟨labelling P ∘ e,(list_inj hy hP).comp e.injective⟩
  have hc' : localCap G o d A :=
    list_cap hsep hP hl (fun j => ⟨(e j).1,(e j).2.property⟩) ho hc
  have hL : l ≤ Fintype.card X := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective o o.injective
  obtain ⟨ha,v,w',hv,hv'⟩ := fix_faces hgap (k := l)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _).trans ht)
  choose g hp' he using (fun c => h c (P c) (hP c) _ _ (split_faces (e := e) hL hv' c))
  let D₁ := fun c (j : ↥(P c)) => cloud G q j.val
  have hf' : fundedLaw δ t U μ β i (row D₁ ∘ e) r (Z₀*r^l) θ (side n) := hf l o hc'
  have hface : faceSlots a₁.val (short θ (side n))
      (row (unpack e _ v) ∘ e) (row (unpack e _ w') ∘ e) := by rw [unpacked,unpacked]; exact hv
  have hx := b.common hg hd hp' hf' ha hface
    (fun c => mul_nonneg (hs c) (prod_nonneg fun j _ => hp c j))
  rw [← list_tax e]
  have hw (T : Record X (side n)) : 0 ≤ 𝓦 T := mul_nonneg (b.hm _) (sq_nonneg _)
  refine le_trans ?_ hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E) ?_)
  · exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun c _ => (he c T hT).1) fun c _ => (he c T hT).2) (hw _)
  intro T _ _
  exact mul_nonneg (prod_nonneg fun c _ => sum_nonneg fun x _ => sum_nonneg fun y _ =>
    (hp' c x y).nn T) (hw _)

end AH.Sweep.Panel.Collection
