module

public import Pairing.LowStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Counting votes at both ends, including loops -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

variable {J : Type} {S : Finset J} {B T : ℝ}

variable {m k : ℕ} {H R : Finset E} {t : E → ℤ}

def weak (N : E → ℕ) (t : E → ℤ) (e : E) (z : Bool) :=
  if z then t e else (N e:ℤ) - t e

def starved (u v : E → C) (a : I → Tag Y E C) (B : ℝ) (m k : ℕ) (t : E → ℤ) :=
  (available u v a B).filter fun e => t e ∉ Tie.centers (volume a e) m k

def loss (u v : E → C) (a : I → Tag Y E C) (B : ℝ) (m k : ℕ)
    (t : E → ℤ) (z : E → Bool) (R : Finset E) :=
  ∀ e ∈ R, e ∈ available u v a B ∧ weak (volume a) t e (z e) ≤ k+(m:ℤ)

omit [Fintype E] [Fintype Y] [Fintype C] in
theorem copies_link (a : I → Tag Y E C) (b : I → Bool) (e : E) (z : Bool) :
    copiesOf a b (link e,z) = (weak (volume a) (flow a b) e z:ℝ) := by
  have he : weak (volume a) (flow a b) e z = (hit (group a) b e z:ℤ) := by
    cases z
    · exact (left ..).symm
    exact (right ..).symm
  rw [he,Int.cast_natCast,hit,copiesOf]
  simp only [Prod.mk.injEq,group,edge_iff,bit]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype Y] [Fintype C] in
theorem starved_loss (hh : R ⊆ starved u v a B m k t) :
    ∃ H ∈ R.powerset, loss u v a B m k t (fun e => decide (e ∈ H)) R := by
  refine ⟨R.filter (fun e => t e ≤ k+(m:ℤ)),mem_powerset.mpr (filter_subset ..),?_⟩
  intro e he
  obtain ⟨ha,hm⟩ := mem_filter.mp (hh he)
  rw [Tie.centers,mem_Icc] at hm
  refine ⟨ha,?_⟩
  unfold weak
  simp only [decide_eq_true_eq,mem_filter,he,true_and]
  split <;> omega

namespace Contract
variable (h : Contract u v p d K P G η)
include h

theorem lossy (w : I → Option Bool) (r : I ≃ Y) (B : ℝ)
    (m k : ℕ) (z : E → Bool) (R : Finset E) :
    trials u v p d P w r (fun a t => bit (loss u v a B m k t z R)) ≤
      Low.price η B (k+(m:ℝ)) ^ R.card * raw K w r := by
  refine h.missing w r R (X := fun e => (link e,z e)) (Z := fun e => endCell u v e (z e))
    (fun i j he => by simpa [link] using (Prod.mk.inj he).1)
    (fun e => ⟨.inr (.inr e),z e,rfl,rfl⟩)
    (fun a b => loss u v a B m k (flow a b) z R) ?_
  intro a b hn ha e he
  obtain ⟨hh,hz⟩ := ha e he
  have hh' := (mem_filter.mp hh).2
  refine ⟨le_trans ?_ (h.reserve hn _),?_⟩
  · unfold endCell; split; exact hh'.2; exact hh'.1
  rw [copies_link]
  exact_mod_cast hz

end Contract
end AH.Label
