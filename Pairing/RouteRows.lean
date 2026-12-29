module

public import Pairing.RouteBin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Bounding a family of weighted rows by an injective encoding -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

theorem pack_rows {X Y U Z : Type} (s : Finset X) (r : X → Finset Y)
    (t : Finset U) (d : U → Finset Z) (f : X → Y → ℝ) (g : U → ℝ)
    (dest : X → Y → U) (label : X → Y → Z)
    (hg : ∀ u ∈ t, 0 ≤ g u)
    (h : ∀ x ∈ s, ∀ y ∈ r x, dest x y ∈ t ∧ label x y ∈ d (dest x y) ∧
      f x y ≤ g (dest x y))
    (hi : ∀ x ∈ s, ∀ y ∈ r x, ∀ x' ∈ s, ∀ y' ∈ r x',
      dest x y = dest x' y' → label x y = label x' y' → x = x' ∧ y = y') :
    ∑ x ∈ s, ∑ y ∈ r x, f x y ≤ ∑ u ∈ t, ((d u).card:ℝ) * g u := by
  let F : (Σ _ : X, Y) → ℝ := fun p => f p.1 p.2
  let G : (Σ _ : U, Z) → ℝ := fun p => g p.1
  let m : (Σ _ : X, Y) → (Σ _ : U, Z) := fun p => ⟨dest p.1 p.2,label p.1 p.2⟩
  have he : ∑ p ∈ s.sigma r, F p ≤ ∑ p ∈ t.sigma d, G p := by
    have hm : (s.sigma r).image m ⊆ t.sigma d := by
      intro a ha
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨hx,hy⟩ := mem_sigma.mp hp
      have hh := h x hx y hy
      exact mem_sigma.mpr ⟨hh.1,hh.2.1⟩
    have hj : Set.InjOn m (↑(s.sigma r)) := by
      rintro ⟨x,y⟩ hp ⟨x',y'⟩ hq he
      obtain ⟨hx,hy⟩ := mem_sigma.mp hp
      obtain ⟨hx',hy'⟩ := mem_sigma.mp hq
      have h₁ : dest x y = dest x' y' := congrArg Sigma.fst he
      have h₂ : label x y = label x' y' := congrArg (fun p : (Σ _ : U, Z) => p.2) he
      obtain ⟨rfl,rfl⟩ := hi x hx y hy x' hx' y' hy' h₁ h₂
      rfl
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm
      (f := G) (fun p hp _ => hg _ (mem_sigma.mp hp).1))
    rw [sum_image hj]
    exact sum_le_sum fun p hp => (h p.1 (mem_sigma.mp hp).1 p.2 (mem_sigma.mp hp).2).2.2
  simpa only [sum_sigma,F,G,sum_const,nsmul_eq_mul] using he

end AH.Route
