module

public import Pairing.RideSplit

/-! # Move the observation to either end without changing the window labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Windows
open Records Sweep Wick.Clock Sweep.Panel

variable {B M N P Q : Type} (ω : Windows M N P Q B)
    {n : ℕ} {D : B → Bin n} {u : Fin (side n)}

def before : Windows Empty (M ⊕ N) P Q B :=
  (Equiv.sumCongr (Equiv.emptySum Empty (M ⊕ N)) (Equiv.refl _)).trans ω

def afterView : Windows (M ⊕ N) Empty P Q B :=
  (Equiv.sumCongr (Equiv.sumEmpty (M ⊕ N) Empty) (Equiv.refl _)).trans ω

theorem before_mid
    (h₁ : ∀ x, u.val ≤ (D (ω.first x)).first)
    (h₂ : ∀ x, u.val ≤ (D (ω.second x)).first)
    (h₃ : ∀ x, (D (ω.early x)).stop ≤ u.val)
    (h₄ : ∀ x, u.val ≤ (D (ω.late x)).first) :
    MidClock ω.before D u :=
  ⟨fun x => x.elim,fun x => match x with | .inl j => h₁ j | .inr j => h₂ j,h₃,h₄⟩

theorem after_mid
    (h₁ : ∀ x, (D (ω.first x)).stop ≤ u.val)
    (h₂ : ∀ x, (D (ω.second x)).stop ≤ u.val)
    (h₃ : ∀ x, (D (ω.early x)).stop ≤ u.val)
    (h₄ : ∀ x, u.val ≤ (D (ω.late x)).first) :
    MidClock ω.afterView D u :=
  ⟨fun x => match x with | .inl j => h₁ j | .inr j => h₂ j,fun x => x.elim,h₃,h₄⟩

end AH.Census.Group.Heat.Windows
