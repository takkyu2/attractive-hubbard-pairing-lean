module

public import Pairing.RouteDice
import Mathlib.Tactic.Linarith

/-! # Averaged detour inequality for one external fiber -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {z w : E → ℤ}

variable {Ω : Type} {μ : Mean Ω} {P : Ω → Map n u v a b}

theorem charges (μ : Mean Ω) (P : Ω → Map n u v a b) (A : Finset E) (N : E → ℕ)
    (k : ℕ) (δ : ℝ) (D : V → ℝ) :
    μ (fun o => μ (fun o' => ∑ z ∈ sector u v N D,
      collision (P o) (P o') δ (high A N (k+1) z) * amount N z)) =
    ∑ z ∈ sector u v N D, charge μ P A N k δ z * amount N z := by
  let g (z : E → ℤ) (o o' : Ω) := collision (P o) (P o') δ (high A N (k+1) z)
  rw [show (fun z => charge μ P A N k δ z * amount N z) =
      (fun z => μ (fun o => μ (fun o' => g z o o' * amount N z))) from
        funext fun z => by simp only [Mean.scale_right,charge,g]]
  rw [← μ.total (fun z o => μ (fun o' => g z o o' * amount N z))]
  exact μ.congr fun o => μ.total (fun z o' => g z o o' * amount N z) _

theorem estimate (h : ∀ o, covers (P o) A) (hw : Window 2 k δ) (μ : Mean Ω)
    (N : E → ℕ) (D : V → ℝ) :
    2*(∑ t ∈ sector u v N D, success μ P A N k t * amount N t) ≤
    (∑ w ∈ sector u v N (D+delta a b), amount N w) +
    ∑ z ∈ sector u v N (D-delta a b), charge μ P A N k δ z * amount N z := by
  rw [← earnings h,← charges]
  refine (average_rows μ _ (fun w o => received (P o) A N k D w) _
    (fun _ he => amount_sector he)).trans ?_
  exact add_le_add le_rfl (μ.mono fun o => μ.mono fun o' => second (h o) (h o') hw N D)

end AH.Route
