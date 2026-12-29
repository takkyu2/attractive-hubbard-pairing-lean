module

public import Pairing.Questions
public import Pairing.CAR

/-! # Canonical fermions, positive traces and an actual second derivative -/

@[expose] public section
noncomputable section
namespace AH

section
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
    (δ : I → X) (t U μ β : ℝ) (i : I) (L : ℕ)

theorem pairFree_eq : pairFree δ t U μ β i L = fluxFree δ t U μ β i false L := rfl
theorem helicity_eq : helicity δ t U μ β i L = stiffness δ t U μ β i L := rfl

end

theorem canonical : CAR := by
  intro X _ s r x y
  exact ⟨c_anti s r x y,c_car s r x y⟩

theorem physical : TwistLaw := by
  intro X I _ _ _ δ t U μ β i L hb
  have hd := fluxFree_derivs δ t U μ β i false L hb
  exact ⟨H_symm δ t U μ,Z_pos δ t U μ β,fun a => phases δ t U μ i false a,
    fun a => ⟨hermitian δ t U μ i false a,twisted_trace δ t U μ β i false a⟩,
    hd.1,hd.2.differentiableAt⟩

end AH
