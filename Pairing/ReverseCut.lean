module

public import Pairing.JointInside

/-! # The same order of endpoints on the two lists of forced fields -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel

variable {n k : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {x y : Fin k → X} {θ : ℝ}
  {c : Cuts X n k} {C : Fin n → Single X}

omit [Fintype X] [AddCommGroup X] in
theorem splice_starts (a b : ℕ) (x y : Fin k → X) :
    (splice a b x (zeroCuts X) y).x = x := by
  funext j
  exact Fin.append_left ..

omit [Fintype X] [AddCommGroup X] in
theorem splice_ends (a b : ℕ) (x y : Fin k → X) (j : Fin k) :
    (splice a b x (zeroCuts X) y).y (Fin.rev j) = y j := by
  simp only [splice,Function.comp_apply]
  rw [show Fin.cast (by omega : k+0 = 0+(0+k)) (Fin.rev j) =
    Fin.natAdd 0 (Fin.natAdd 0 (Fin.rev j)) from Fin.ext (by simp),
    Fin.append_right,Fin.append_right,Function.comp_apply,Fin.rev_rev]

omit [AddCommGroup X] in
theorem shifted_ends (h : ∀ j, c.y (Fin.rev j) = y j) :
    nodes I (c.w ∘ Fin.rev) y = ends I c ∘ Fin.rev := by
  funext j
  exact Prod.ext rfl (h j).symm

theorem reverse_total (hc : c.holds C) (hx : c.x = x) (hy : ∀ j, c.y (Fin.rev j) = y j) :
    ∑ T : Record X n, Panel.forced δ t U μ β i
        (nodes I (c.w ∘ Fin.rev) y) (nodes I c.v x) T =
      cutMass δ t U μ β i c := by
  rw [shifted_ends hy,← hx]
  apply sum_congr rfl
  intro T _
  unfold Panel.forced
  have hi := ends_inj (I := I) hc
  have h₁ : Function.Involutive (@Fin.rev k) := Fin.rev_rev
  have he : Set.range (ends I c ∘ Fin.rev) = Set.range (ends I c) :=
    Set.ext fun z => by
      constructor
      · rintro ⟨a,rfl⟩; exact ⟨a.rev,rfl⟩
      rintro ⟨a,rfl⟩
      exact ⟨a.rev,congrArg _ (Fin.rev_rev _)⟩
  exact congrArg (Records.mass U β T * ·) (force_reorder _ (hi.comp h₁.injective)
    hi he (Equiv.refl _) (v := nodes I c.v c.x) (v' := nodes I c.v c.x) (fun _ => rfl))

end AH.Sweep
