module

public import Pairing.ScopeGroup
import Mathlib.Tactic.Positivity

/-! # Joint prices for a fixed set of qualifying marks with no cap on unselected occupants -/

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

def Witness (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V Y : Finset X) (a₁ a₂ z₀ : Fin (side n))
    (E : Finset (Record X (side n))) (f : X → Record X (side n) → Prop)
    (q r s π : ℝ) :=
  0 ≤ s ∧ 0 ≤ π ∧
  (∀ T ∈ E, ∀ j ∈ Y, f j T → Wick.Clock.onSpan (finePins I T) (pinSlot X I z₀) j) ∧
  ∃ p : X → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ j, r*p j ≤ π) ∧
    Factorial δ t U μ β H i G M K L a k D R S B V Y a₁ a₂ E
      (fun j T => if f j T then 1 else 0) q s p

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    {π : C → ℝ} {f : C → X → Record X (side n) → Prop}
    (h : ∀ c, Witness δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (f c) q r (s c) (π c)) (hr : 0 ≤ r)
include b hg hd hy hsep hgap ht hf h hr

theorem Bounds.selected
    (hP : ∀ c, P c ⊆ Y c) (hA : ∀ c, ((P c).card:ℝ) ≤ A)
    (he : E' ⊆ E) (h₁ : ∀ T ∈ E', ∀ c, ∀ j ∈ P c, f c j T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, s c * (π c)^(P c).card := by
  have hz := Z_pos δ t U μ β
  have hs c := (h c).1
  have hπ c := (h c).2.1
  rcases E'.eq_empty_or_nonempty with hE|⟨T₀,hT₀⟩
  · rw [hE,sum_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun c _ => by have := hs c; have := hπ c; positivity)
  choose p hn hp hfact using fun c => (h c).2.2.2
  let φ c j T : ℝ := if f c j T then 1 else 0
  have hu : ∀ c d, c ≠ d → Disjoint (P c) (P d) :=
    fun c e hce => (hy c e hce).mono (hP c) (hP e)
  have hsep' : distinctCells G d P :=
    fun z c e x hx hx' y hy' hy'' => hsep z c e x (hP c hx) hx' y (hP e hy') hy''
  have hcap : ∀ T ∈ E', ∀ c, capped G (P c) z₀ d A T :=
    fun T _ c _ => (Nat.cast_le.mpr (card_filter_le ..)).trans (hA c)
  have hφ : ∀ T ∈ E', ∀ c, ∀ j ∈ P c, φ c j T = 1 :=
    fun T hT c j hj => ite_eq_left (h₁ T hT c j hj)
  have h₀ : present E' φ P := ⟨T₀,hT₀,fun c j hj => by rw [hφ _ hT₀ _ _ hj]; exact one_ne_zero⟩
  have hw : ∑ T ∈ E', 𝓦 T = records (𝓦) E' φ P := by
    apply sum_congr rfl
    intro T hT
    rw [prod_eq_one (fun c _ => prod_eq_one (fun j hj => hφ T hT c j hj)),one_mul]
  rw [hw,prod_mul_distrib,← mul_assoc]
  refine (b.factorial (Y := P) (K := K) (M := M) (S := S) (B := B) hg hd hu hsep' hgap ht hf hs hn hcap
    (fun T hT c j hj _ => (h c).2.2.1 T (he hT) j (hP c hj) (h₁ T hT c j hj))
    ?_ (fun _ => Subset.rfl) h₀).trans ?_
  · intro c U₁ hU u v hv
    obtain ⟨g,hg,hh⟩ := hfact c U₁ (hU.trans (hP c)) u v hv
    exact ⟨g,hg,fun T hT => hh T (he hT)⟩
  have hd' := prod_nonneg (s := univ) (f := s) fun c _ => hs c
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine prod_le_prod₀ (fun c _ => prod_nonneg fun j _ => mul_nonneg hr (hn c j)) ?_
  intro c _
  rw [← prod_const]
  exact prod_le_prod₀ (fun j _ => mul_nonneg hr (hn c j)) (fun j _ => hp c j)

end AH.Sweep.Panel.Collection
