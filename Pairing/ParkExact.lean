module

public import Pairing.ParkBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive unbounded representation of symmetric tags at fixed endpoint demands -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

variable {γ q : ℝ}

abbrev Ledger (n : ℕ) := Tie.Kit.Input (Bond n)

def mass (G : Dial (Bond n)) (w : Ledger n) :=
  if Tie.Kit.start G w.1 w.2.1 ∧ works G.m G.h w.1 w.2.2 then
    (model G).fixedRate G w.2.1 w.1 * Tie.Kit.product G w.1 w.2.1 w.2.2 else 0

theorem mass_entry (hh : 0 < G.h) : mass G = (model G).entry G := by
  funext w
  rw [mass,Tie.Kit.entry,allowed_iff hh]

theorem enough.weight (hg : enough G γ) (hh : 0 < G.h) : Weight (mass G) := by
  rw [mass_entry hh]
  exact (ensure hg).weight (determined G)

theorem mass_sum (hh : 0 < G.h) : HasSum (mass G) (∏ e, (2:ℝ)^(G.n e)) := by
  rw [mass_entry hh]
  exact (determined G).total

theorem enough.positive (hg : enough G γ) (F : Finset (Bond n)) {c : Field n}
    (hc : c ∈ Tie.base G.n) : 0 < (model G).fixedRate G c F :=
  (ensure hg).fixed_pos hc F

def sector (G : Dial (Bond n)) (D : Site n → ℝ) (w : Ledger n) :=
  if demand (w.2.1+w.2.2) = D then mass G w else 0

theorem law (hh : 0 < G.h) (D : Site n → ℝ) (f : (Bool → ℝ) → ℝ) :
    HasSum (fun w => sector G D w * f (crossings n (w.2.1+w.2.2)))
      (∑ t ∈ Tie.base G.n, Tie.weight Prod.fst tip G.n D t * f (crossings n t)) := by
  simpa only [sector,mass_entry hh,ite_mul,zero_mul] using at_source G D f

def endpoints {E C Y : Type} [Fintype E] [Fintype Y]
    (i j : E → C) (p : Bool → C) (N : E → ℕ) (b : Y → C) (s : Option Bool) (f : (E → ℤ) → ℝ) :=
  ∑ r : Tie.Choices N, ∑ l : Tie.Task N ≃ Y,
    if Tie.Good (Tie.request i j p N s r) b l then f (Tie.flow N r) else 0

theorem collapse {E C Y : Type} [Fintype E] [Fintype C] [Fintype Y]
    (i j : E → C) (p : Bool → C) (N : E → ℕ) (b : Y → C) (s : Option Bool) (f : (E → ℤ) → ℝ) :
    endpoints i j p N b s f = Tie.copies (Tie.Task N) b * ∑ t ∈ Tie.base N,
      Tie.weight i j N (Tie.quota i p N b - Tie.change p s) t * f t :=
  Tie.law i j p N b s f

theorem tags {Y : Type} [Fintype Y] (hh : 0 < G.h) (b : Y → Site n)
    (p : Bool → Site n) (s : Option Bool) (f : (Bool → ℝ) → ℝ) :
    HasSum (fun w => Tie.copies (Tie.Task G.n) b *
        (sector G (Tie.quota Prod.fst p G.n b - Tie.change p s) w * f (crossings n (w.2.1+w.2.2))))
      (endpoints Prod.fst tip p G.n b s (fun t => f (crossings n t))) := by
  rw [collapse]
  exact (law hh _ f).mul_left _

end AH.Park
