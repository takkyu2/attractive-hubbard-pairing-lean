module

public import Pairing.GateService

/-! # Bounds using the number of lattice directions at either end of a gate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep

variable {X I : Type} [AddCommGroup X] (δ : I → X)

def color : Index X I → Option (Dir I)
  | .inl a => some (a.1.2,a.2)
  | .inr _ => none

theorem gate_unique (f : Index X I → X) (hf : f = head δ ∨ f = tail δ)
    {a b : Index X I} (hu : f a = f b) (hc : color a = color b) : a = b := by
  cases a with
  | inr a =>
    cases b with
    | inl b => contradiction
    | inr b => rw [show a = b by rcases hf with rfl|rfl <;> exact hu]
  | inl a =>
    cases b with
    | inr b => contradiction
    | inl b =>
      obtain ⟨⟨x,i⟩,d⟩ := a
      obtain ⟨⟨y,j⟩,e⟩ := b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hc)
      have hh : x = y := by
        rcases hf with rfl|rfl <;> cases d <;> simpa [head,tail,dst,src] using hu
      rw [hh]

variable [Fintype I] {α : Type} {N : ℕ}

theorem gate_count (f : Index X I → X) (hf : f = head δ ∨ f = tail δ)
    (u : α → Fin N) (l : α → Index X I) (hi : ∀ i j, u i = u j → l i = l j → i = j)
    (B : Finset α) (D : Finset (Fin N × X)) (hm : ∀ i ∈ B, (u i,f (l i)) ∈ D) :
    B.card ≤ D.card * (2 * Fintype.card I + 1) := by
  let g := fun i => ((u i,f (l i)),color (l i))
  have he : Function.Injective g := by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
    exact hi i j h₃ (gate_unique δ f hf h₄ h₂)
  have hs : B.image g ⊆ D ×ˢ (univ : Finset (Option (Dir I))) := by
    intro t ht
    obtain ⟨i,hb,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨hm i hb,mem_univ _⟩
  simpa only [card_image_of_injective B he,card_product,card_univ,Fintype.card_option,dir_card]
    using card_le_card hs

end AH.Sweep
