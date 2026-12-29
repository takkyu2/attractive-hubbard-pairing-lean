module

public import Pairing.ExcessList
public import Pairing.Tax
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An observed value counts at least once among the programs of a record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {u : ℕ}

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}
local notation "W₁" => original δ t U μ β i

/-- Use the same classical equality on labels as in `earnings` when specializing to `Fin`. -/
@[instance_reducible] def programFintype (ι : Type) [Fintype ι] (I : Type) [Fintype I] (D : B → Bin n) :
    Fintype (Program ι I D) := inferInstance

variable {o : Fin l → X}

omit [Fintype W] [Fintype Q] in

set_option maxHeartbeats 320000 in
theorem record_paid
    (G : (Fin l → X) → (Fin l → X) → Program (Fin l) I D → Record X (side n) → Prop)
    (hw : ∀ T : Record X (side n), 0 ≤ W₁ T)
    (hp : ∀ x m n, 0 ≤ f x m n)
    (hv : ∀ T ∈ E, (∀ j, φ (o j) T ≠ 0) →
      ∃ x y b, G x y b T ∧
        ∀ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j) = φ (o j) T) :
    Excess.listed W₁ E φ o ≤
      ∑ x, ∑ y, earnings δ t U μ β i D
        (fun s => ∏ j, seeded w δ (x j) (o j) (f (o j)) (s j)) (G x y) := by
  let p (x : Fin l → X) (_ : Fin l → X) (b : Program (Fin l) I D) :=
    ∏ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j)
  have h (x y : Fin l → X) (b : Program (Fin l) I D) : 0 ≤ p x y b :=
    prod_nonneg fun j _ => seeded_nn w (x j) (o j) (hp (o j)) (b.1 j)
  let _ := programFintype (Fin l) I D
  unfold earnings
  refine listed_of_earnings (o := o) (D := E) (f := φ) G p hw h ?_
  intro T hT hφ
  obtain ⟨x,y,b,hb,hb'⟩ := hv T hT hφ
  refine ⟨x,y,b,hb,le_of_eq ?_⟩
  exact prod_congr rfl fun j _ => (hb' j).symm

end AH.Census.Group
