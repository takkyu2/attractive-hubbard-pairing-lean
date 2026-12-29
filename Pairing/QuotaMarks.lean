module

public import Pairing.QuotaMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for archived witnesses selected with knowledge of the original closed state -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I] [Fintype Ω]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ}
  {A : J → Prop} {free : J → Finset (Link n)} {marks : Ω → Finset I}

variable {P : Book Link.src Link.dst (pins3 a b) J} {t : Ω → Link n → ℤ}

variable {M η : ℝ}
local notation "𝓜" => mix P A μ idx free marks

omit [Fintype I] [Fintype J] in
theorem archived (hs : ∀ j, P.rate A j * P.size s j ≤ η) (he : 0 ≤ η) (hb : η ≤ M)
    (hg : Grants μ marks 1 (outsidePrice K (q^2) cost)) :
    ((𝓜).law Link.src Link.dst (fun o => P.due s (idx o))).buys
      (fun z => marks z.1) M (outsidePrice K (q^2) cost) := by
  intro R
  rw [integrate (F := fun o _ => bit (R ⊆ marks o))]
  have hh (o : Ω) :
      P.rate A (idx o) * P.part s (idx o) (fun _ => bit (R ⊆ marks o)) ≤ η * bit (R ⊆ marks o) := by
    rw [Book.part_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs _) (bit_nn _)
  apply (μ.mono hh).trans
  rw [Mean.scale]
  have hh' := hg R
  rw [one_mul] at hh'
  refine mul_le_mul hb hh' (μ.nonneg fun _ => bit_nn _) (he.trans hb)

def bought (P : Book Link.src Link.dst (pins3 a b) J) (A : J → Prop)
    (free : J → Finset (Link n)) (s : Option Bool) (k : ℕ) (q Z : ℝ) :=
  ∀ R : Finset (Link n), P.sum s (fun j w =>
    bit (R ⊆ Route.high (free j) (P.N j) k w) * bit (A j)) ≤
      Z * ∏ e ∈ R, insidePrice (7^4) (q^2) e

omit [Fintype I] in
theorem replay (h : P.Observed μ idx t Z) (hz : 0 < Z)
    (hm : 1 ≤ M) (hs : bought P A free s k q Z) (hq : 0 < q) :
    ((𝓜).law Link.src Link.dst (fun o => P.due s (idx o))).buys
      (fun z => Route.high (free (idx z.1)) (P.N (idx z.1)) k z.2)
      M (insidePrice (7^4) (q^2)) := by
  intro R
  let F := fun j w => bit (R ⊆ Route.high (free j) (P.N j) k w)
  rw [integrate (F := fun o => F (idx o))]
  have hh := (h.redraw (A := A) s F (fun _ _ => bit_nn _)).trans (hs R)
  exact (le_of_mul_le_mul_left hh hz).trans (le_mul_of_one_le_left
    (prod_nonneg (fun _ _ => (toll_pos _ _ (pow_pos hq 2)).le)) hm)

omit [Fintype I] in
theorem paid (h : P.Observed μ idx t Z) (hz : 0 < Z) (hm : 1 ≤ M)
    (hη : ∀ j, P.rate A j * P.size s j ≤ η) (he : 0 ≤ η) (hb : η ≤ M)
    (hg : Grants μ marks 1 (outsidePrice K (q^2) cost))
    (hs : bought P A free s k q Z) (hq : 0 < q) :
    (𝓜).purchased Link.src Link.dst q (7^4) K k cost (fun o => P.due s (idx o)) M :=
  ⟨archived (idx := idx) (free := free) hη he hb hg, replay (marks := marks) h hz hm hs hq⟩

end AH.Quotas
