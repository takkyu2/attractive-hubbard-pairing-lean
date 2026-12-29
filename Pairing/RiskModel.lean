module

public import Pairing.RiskPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Large witness flags carried alongside the original exploration tree -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

structure MapData (n : ℕ) (Ω : Type) where
  sites : Ω → Finset (Site n)
  clear : Ω → Request n → Prop
  alarm : Ω → Request n → Prop

variable {D : MapData n Ω} {o : Ω}

def marks (D : MapData n Ω) (o : Ω) (C : List (Request n)) :=
  (C.map fun a => bit (D.alarm o a)).prod

@[simp] theorem marks_nil (D : MapData n Ω) (o : Ω) : marks D o [] = 1 := rfl
@[simp] theorem marks_cons (D : MapData n Ω) (o : Ω) (a : Request n) (C : List (Request n)) :
    marks D o (a::C) = bit (D.alarm o a) * marks D o C := rfl

structure Scheme (μ : Mean Ω) (D : MapData n Ω) : Prop where
  start : ∀ o x, D.clear o (0,x) → x ∈ D.sites o → D.alarm o (0,x)
  prev : ∀ o j x, D.clear o (j+1,x) → ¬D.alarm o (j+1,x) → D.clear o (j,x)
  both : ∀ o j x y, y ∈ ringSites j x → D.clear o (j+1,x) → ¬D.alarm o (j+1,x) →
    D.clear o (lag j,x) ∧ D.clear o (lag j,y)
  joint : ∀ C, C.Pairwise apart → μ (fun o => marks D o C) ≤ priceOf fine C
  dirty : ∀ j x, μ (fun o => bit (¬D.clear o (j,x))) ≤ baseFee j

abbrev Sample (n : ℕ) (Ω : Type) := Ω × History n

def alive (D : MapData n Ω) (p : Sample n Ω) (a : Request n) :=
  bit (D.clear p.1 a)*seen p.2 a

def due (D : MapData n Ω) (p : Sample n Ω) (Q : List (Request n)) :=
  (Q.map (alive D p)).prod

def checks (D : MapData n Ω) (o : Ω) (Q : List (Request n)) :=
  (Q.map fun a => bit (D.clear o a)).prod

def carry (D : MapData n Ω) (j : ℕ) (p : Sample n Ω) (Q : List (Request n)) :=
  checks D p.1 Q * bundle j p.2 Q

@[simp] theorem due_nil (D : MapData n Ω) (p : Sample n Ω) : due D p [] = 1 := rfl
@[simp] theorem due_cons (D : MapData n Ω) (p : Sample n Ω) (a : Request n) (Q : List (Request n)) :
    due D p (a::Q) = alive D p a * due D p Q := rfl
@[simp] theorem carry_nil (D : MapData n Ω) (j : ℕ) (p : Sample n Ω) : carry D j p [] = 1 :=
  mul_one _
theorem carry_cons (D : MapData n Ω) (j : ℕ) (p : Sample n Ω) (a : Request n)
    (Q : List (Request n)) : carry D j p (a::Q) =
    bit (D.clear p.1 a)*ticket j p.2 a * carry D j p Q := by
  change (_ * checks D p.1 Q) * (ticket _ _ _ * bundle _ _ _) = _ * (_ * _)
  ring

theorem due_eq (D : MapData n Ω) (p : Sample n Ω) (Q : List (Request n)) :
    due D p Q = checks D p.1 Q * request p.2 Q := by
  induction Q with
  | nil => exact (one_mul 1).symm
  | cons a Q ih =>
    rw [due_cons,ih,alive,req_cons]
    change _ = (bit _ * checks D p.1 Q) * _
    ring

end AH.Risk
