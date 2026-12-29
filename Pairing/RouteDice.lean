module

public import Pairing.RouteSecond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent auxiliary routes, with no division by a sector partition function -/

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

theorem average_cross (μ : Mean Ω) (f : Ω → ℝ) {r : ℝ} (hr : 0 < r) :
    2*μ f ≤ r + μ (fun o => μ (fun o' => f o * f o' / r)) := by
  simp only [div_eq_mul_inv,Mean.scale_right,Mean.scale]
  rw [← div_eq_mul_inv]
  rw [← sub_le_iff_le_add',le_div_iff₀ hr]
  nlinarith [sq_nonneg (r-μ f)]

theorem average_rows {X : Type} (μ : Mean Ω) (s : Finset X) (f : X → Ω → ℝ)
    (g : X → ℝ) (hg : ∀ x ∈ s, 0 < g x) :
    2*μ (fun o => ∑ x ∈ s, f x o) ≤
      (∑ x ∈ s, g x) + μ (fun o => μ (fun o' => ∑ x ∈ s, f x o*f x o'/g x)) := by
  rw [μ.total f,mul_sum]
  have hh := sum_le_sum fun x hx => average_cross μ (f x) (hg x hx)
  rw [sum_add_distrib,← μ.total (fun x o => μ (fun o' => f x o*f x o'/g x))] at hh
  exact hh.trans_eq (congrArg (_ + ·) (μ.congr fun o =>
    (μ.total (fun x o' => f x o * f x o' / g x) s).symm))

def success (μ : Mean Ω) (P : Ω → Map n u v a b) (A : Finset E) (N : E → ℕ)
    (k : ℕ) (t : E → ℤ) := μ fun o => bit ((P o).ok (high A N k t))

def charge (μ : Mean Ω) (P : Ω → Map n u v a b) (A : Finset E) (N : E → ℕ)
    (k : ℕ) (δ : ℝ) (z : E → ℤ) :=
  μ fun o => μ fun o' => collision (P o) (P o') δ (high A N (k+1) z)

theorem earnings (h : ∀ o, covers (P o) A) (μ : Mean Ω) (N : E → ℕ) (k : ℕ) (D : V → ℝ) :
    μ (fun o => ∑ w ∈ sector u v N (D+delta a b), received (P o) A N k D w) =
      ∑ t ∈ sector u v N D, success μ P A N k t * amount N t := by
  simp only [fun o => total_received (h o) N k D,issued,sum_filter]
  conv_rhs =>
    unfold success
    simp only [← Mean.scale_right]
    rw [← μ.total (fun t o => bit ((P o).ok (high A N k t)) * amount N t)]
  simp only [bit,ite_mul,one_mul,zero_mul]

end AH.Route
