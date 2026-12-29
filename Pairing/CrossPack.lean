module

public import Pairing.CrossDebit
public import Pairing.FundedCuts

/-! # Packing all the endpoint choices into one ordered list of sites -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group


variable {X C : Type} {κ : C → Type} {l : ℕ}

def unpack (e : Fin l ≃ (Σ c, κ c)) (X : Type) :
    (Fin l → X) ≃ ((c : C) → κ c → X) where
  toFun g c j := g (e.symm ⟨c,j⟩)
  invFun f := row f ∘ e
  left_inv g := funext fun i => congrArg g (e.symm_apply_apply i)
  right_inv f := funext fun c => funext fun j => congrArg (row f) (e.apply_symm_apply ⟨c,j⟩)

theorem unpacked (e : Fin l ≃ (Σ c, κ c)) (x : Fin l → X) :
    row (unpack e X x) ∘ e = x := (unpack e X).left_inv x

variable [Fintype C] [∀ c, Fintype (κ c)]

theorem unpack_law (e : Fin l ≃ (Σ c, κ c)) (p : ∀ c, κ c → X → ℝ) (x : Fin l → X) :
    ∏ c, ∏ j, p c j (unpack e X x c j) = Supply.law (row p ∘ e) x := by
  let f := fun j : Σ c, κ c => row p j (x (e.symm j))
  exact (Fintype.prod_sigma f).symm.trans
    (Fintype.prod_equiv e.symm f _ fun j => by simp [f])

theorem sum_products {α : C → Type} [∀ c, Fintype (α c)] (P : ∀ c, α c → α c → ℝ) :
    (∏ c, ∑ x, ∑ y, P c x y) =
      ∑ x : ∀ c, α c, ∑ y : ∀ c, α c, ∏ c, P c (x c) (y c) := by
  rw [Fintype.prod_sum (κ := α) (f := fun c x => ∑ y, P c x y)]
  exact sum_congr rfl fun x _ => Fintype.prod_sum (κ := α) (fun c y => P c (x c) y)

end AH.Sweep.Panel.Collection
