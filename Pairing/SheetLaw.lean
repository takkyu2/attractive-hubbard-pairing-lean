module

public import Pairing.SheetFixed
import Mathlib.Tactic.Linarith

/-! # The unconditioned comparison for weighted records with a prescribed initial event -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

theorem compare_prod {X Y : Type} {f g h : X × Y → ℝ}
    (hf : Summable f) (hg : Summable g) (hh : Summable h)
    (hs : ∀ x, (∑' y, f (x,y)) ≤ (∑' y, g (x,y)) + ∑' y, h (x,y)) :
    ∑' z, f z ≤ (∑' z, g z) + ∑' z, h z := by
  rw [hf.tsum_prod,hg.tsum_prod,hh.tsum_prod,← hg.prod.tsum_add hh.prod]
  exact hf.prod.tsum_le_tsum hs (hg.prod.add hh.prod)

def value (w : Ledger n) := w.2.1 + w.2.2

def earning (G : Dial (Bond n)) (T : Trial (realFlow p) bgt) (w : Ledger n) :=
  benefit T G.m G.h w.1 w.2.2

def portion (G : Dial (Bond n)) (A₀ : Field n → Prop) (w : Ledger n) :=
  mass G w * bit (A₀ (value w))

theorem Ready.mass_part (hr : Ready G γ) (E : Field n → Prop) : Weight (portion G E) :=
  (hr.budget.weight hr.positive).mask (fun w => E (value w))

theorem Ready.paid (hr : Ready G γ) (T : Trial (realFlow p) bgt) (E : Field n → Prop) :
    Weight (fun w => portion G E w * earning G T w) :=
  (hr.mass_part E).test (b := reward bgt) (fun _ => benefit_nn ..) (fun _ => benefit_le ..)

theorem pay_ledger (T : Trial (realFlow p) bgt) (L : Gauge p) (hr : Ready G γ)
    (ha : ∀ z, A₀ z → L.W (realFlow z) = 0) (hp : ∀ e, (p e).natAbs ≤ 2)
    (hb : reaches p 1 A₀ B₀) (hc : reaches p (-1) A₀ C₀) :
    (∑' w, portion G A₀ w * earning G T w) ≤
      (∑' w, portion G B₀ w) + ∑' w, portion G C₀ w := by
  have h₁ := (hr.paid T A₀).sum
  have h₂ := (hr.mass_part B₀).sum
  have h₃ := (hr.mass_part C₀).sum
  refine compare_prod h₁ h₂ h₃ fun F =>
    compare_prod (h₁.prod_factor F) (h₂.prod_factor F) (h₃.prod_factor F)
      fun a₀ => pay_fixed T L hr ha hp hb hc F a₀

end AH.Park
