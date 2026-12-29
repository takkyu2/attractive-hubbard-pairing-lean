module

public import Pairing.RouteAverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The two-route bound with an adjustable Cauchy multiplier -/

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

theorem scaled_cross (μ : Mean Ω) (f : Ω → ℝ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    2*s*μ f ≤ s^2*r + μ (fun o => μ (fun o' => f o * f o' / r)) := by
  simp only [div_eq_mul_inv,Mean.scale_right,Mean.scale]
  rw [← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ hr]
  nlinarith [sq_nonneg (s*r-μ f)]

theorem scaled_rows {X : Type} (μ : Mean Ω) (s : Finset X) (f : X → Ω → ℝ)
    (g : X → ℝ) (hg : ∀ x ∈ s, 0 < g x) (a : ℝ) :
    2*a*μ (fun o => ∑ x ∈ s, f x o) ≤
      a^2*(∑ x ∈ s, g x) + μ (fun o => μ (fun o' => ∑ x ∈ s, f x o*f x o'/g x)) := by
  rw [μ.total f,mul_sum,mul_sum]
  have hh := sum_le_sum fun x hx => scaled_cross μ (f x) a (hg x hx)
  rw [sum_add_distrib,← μ.total (fun x o => μ (fun o' => f x o*f x o'/g x))] at hh
  exact hh.trans_eq (congrArg (_ + ·) (μ.congr fun o =>
    (μ.total (fun x o' => f x o * f x o' / g x) s).symm))

theorem scaled (h : ∀ o, covers (P o) A) (hw : Window 2 k δ) (μ : Mean Ω)
    (N : E → ℕ) (D : V → ℝ) (s : ℝ) :
    2*s*(∑ t ∈ sector u v N D, success μ P A N k t * amount N t) ≤
    s^2*(∑ w ∈ sector u v N (D+delta a b), amount N w) +
    ∑ z ∈ sector u v N (D-delta a b), charge μ P A N k δ z * amount N z := by
  rw [← earnings h,← charges]
  refine (scaled_rows μ _ (fun w o => received (P o) A N k D w) _
    (fun _ he => amount_sector he) s).trans ?_
  exact add_le_add le_rfl (μ.mono fun o => μ.mono fun o' => second (h o) (h o') hw N D)

end AH.Route
