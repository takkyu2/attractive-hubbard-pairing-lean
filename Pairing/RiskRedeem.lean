module

public import Pairing.RiskNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint moments with disjoint requests for earlier stages and exogenous witnesses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

def PaidUp (D : MapData n Ω) (j : ℕ) (W : Mean (Sample n Ω)) :=
  ∀ Q C, Valid j Q → Safe Q C →
    W (fun p => due D p Q * marks D p.1 C) ≤ priceOf baseFee Q * priceOf fine C

theorem redeem_all (hs : Scheme μ D) (hp : PaidUp D j W) (h : Plan j Q R C) :
    W (fun p => carry D j p Q * (due D p R * marks D p.1 C)) ≤
      priceOf baseFee Q * (priceOf baseFee R * priceOf fine C) := by
  induction Q generalizing R C with
  | nil => simpa using hp R C h.q.old h.old
  | cons a Q ih =>
    rcases a with ⟨i,x⟩
    have hi : i ≤ j+1 := h.q.next.2 (i,x) (List.mem_cons_self ..)
    rw [price_cons,mul_assoc]
    rcases hi.eq_or_lt with hi|hi
    · subst i
      have h₁ := ih (h.single (back j x) le_rfl)
      have h₂ := fun y hy => ih (h.pair (y := y) hy)
      have h₃ := ih h.alarm
      have hv := node (j := j) hs W
        (fun p => carry D j p Q * (due D p R * marks D p.1 C)) x
        (v := priceOf baseFee Q * (priceOf baseFee R * priceOf fine C))
        (mul_nonneg (by simpa using credit Q []) (credit R C))
        (fun _ => mul_nonneg (carry_nn ..) (mul_nonneg (due_nn ..) (marks_nn ..)))
        (by simpa only [due_cons,price_cons,mul_assoc,mul_comm,mul_left_comm] using h₁)
        (fun y hy => by simpa only [due_cons,price_cons,mul_assoc,mul_comm,mul_left_comm] using h₂ y hy)
        (by simpa only [marks_cons,price_cons,mul_assoc,mul_comm,mul_left_comm] using h₃)
      simpa only [carry_cons,mul_assoc] using hv
    have hk := h.single (b := (i,x)) (by simp [inside]) (show i ≤ j by omega)
    simp only [carry_cons,ticket,hi.ne,ite_false]
    simpa only [due_cons,price_cons,alive,mul_assoc,mul_comm,mul_left_comm] using ih hk

theorem promote (hs : Scheme μ D) (hp : PaidUp D j (state μ D j)) :
    PaidUp D (j+1) (state μ D (j+1)) := by
  intro Q C hv hc
  refine (advance μ D hv C).trans ?_
  have ht : Plan j Q [] C :=
    ⟨⟨hv,⟨by simp,by simp⟩,by simp⟩,hc,⟨hc.pair,by simp⟩⟩
  simpa only [due_nil,price_nil,one_mul] using redeem_all hs hp ht

end AH.Risk
