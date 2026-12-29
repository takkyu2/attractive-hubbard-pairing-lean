module

public import Pairing.CubeTrip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One joint normalization for all external data and all allowed currents -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

variable [Fintype I] {K : ℕ} {Z₀ : Ω → Finset I} {W₀ : Ω → Finset E}
  {c₁ c₂ : ℝ}

variable {α H₀ B₀ : ℝ} {k : ℕ} {H : Mass Ω} {Λ : Type} {π : Mean Λ}
  {T : Λ → Map n u v a b}

variable {J : Type} [Fintype J] {D₀ : J → Cell n → ℝ}

structure Swarm (n : ℕ) (E I J : Type) where
  weight : J → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  N : J → E → ℕ
  D : J → Cell n → ℝ
  free : J → Finset E
  marks : J → Finset I

abbrev State (E J : Type) := Σ _ : J, (E → ℤ)

namespace Swarm

variable (S : Swarm n E I J) (u v : E → Cell n)

def law (D₀ : J → Cell n → ℝ) : Mass (State E J) where
  entries := univ.sigma fun i => sector u v (S.N i) (D₀ i)
  wt z := S.weight z.1 * amount (S.N z.1) z.2
  pos _ _ := mul_nonneg (S.nonneg _) (amount_nn ..)

def plus (a b : Cell n) := S.law u v fun i => S.D i + delta a b
def minus (a b : Cell n) := S.law u v fun i => S.D i - delta a b
def base := S.law u v S.D

omit [Fintype I] in
theorem law_sum (D₀ : J → Cell n → ℝ) (f : State E J → ℝ) :
    (S.law u v D₀).sum f =
      ∑ i, S.weight i * ∑ t ∈ sector u v (S.N i) (D₀ i), f ⟨i,t⟩ * amount (S.N i) t := by
  simp only [law,Mass.sum,sum_sigma,mul_sum,mul_assoc,mul_comm]

omit [Fintype I] in
theorem law_total (D₀ : J → Cell n → ℝ) :
    (S.law u v D₀).total =
      ∑ i, S.weight i * ∑ t ∈ sector u v (S.N i) (D₀ i), amount (S.N i) t := by
  simp only [Mass.total,law_sum,one_mul]

def purchased (q : ℝ) (d K k : ℕ) (cost : I → ℕ) (D₀ : J → Cell n → ℝ) (B₀ : ℝ) :=
  bill (S.law u v D₀) K d q B₀ cost (fun z => S.marks z.1)
    (fun z => high (S.free z.1) (S.N z.1) k z.2)

def openRoads (loc : I → Cell n) (cost : I → ℕ) :=
  ∀ i, safeEdges u v loc cost (S.marks i) (S.free i)

variable {u v}

def path (T : Λ → Map n u v a b) (loc : I → Cell n) (cost : I → ℕ) (i : J) (j : Λ) :=
  fill (T j) loc cost (S.marks i)

def sent (π : Mean Λ) (T : Λ → Map n u v a b) (loc : I → Cell n) (cost : I → ℕ) (k : ℕ)
    (z : State E J) :=
  Route.success π (S.path T loc cost z.1) (S.free z.1) (S.N z.1) k z.2

def debt (π : Mean Λ) (T : Λ → Map n u v a b) (loc : I → Cell n) (cost : I → ℕ) (k : ℕ)
    (δ : ℝ) (z : State E J) :=
  charge π (S.path T loc cost z.1) (S.free z.1) (S.N z.1) k δ z.2

omit [Fintype I] in
theorem compare {T : Λ → Map n u v a b} (hr : S.openRoads u v loc cost)
    (ht : Expedition π T α B₀) (hw : Tie.Window 2 k δ) (s : ℝ) :
    2*s * (S.base u v).sum (S.sent π T loc cost k) ≤
      s^2*(S.plus u v a b).total +
      (S.minus u v a b).sum (S.debt π T loc cost k δ) := by
  rw [base,plus,minus,law_sum,law_sum,law_total,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,mul_left_comm (s^2),← mul_add]
  exact mul_le_mul_of_nonneg_left (scaled (P := S.path T loc cost i)
    (fun j => cover (M := T j) (hr i) (ht.lower j)) hw π (S.N i) (S.D i) s) (S.nonneg i)

end Swarm
end AH.Cubic
