module

public import Pairing.VeilRate
public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting a witness for every member of a joint request -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable {R : Type} {U : Spot C → Finset R} {P : Ω → Spot C → R → Prop}
    {w : Spot C → R → ℝ}

def marked (U : Spot C → Finset R) (P : Ω → Spot C → R → Prop) (o : Ω) (s : Spot C) :=
  ∃ z ∈ U s, P o s z

abbrev Options (U : Spot C → Finset R) (S : Finset (Spot C)) := (j : ↥S) → ↥(U j.val)

theorem option_sum (U : Spot C → Finset R) (P : Ω → Spot C → R → Prop) (S : Finset (Spot C))
    (o : Ω) :
    seen (marked U P) S o ≤
      ∑ i : Options U S, bit (∀ j : ↥S, P o j.val (i j).val) := by
  by_cases hh : ∀ s ∈ S, marked U P o s
  · have hm (s : ↥S) : ∃ z ∈ U s.val, P o s.val z := hh s.val s.property
    choose i hi hp using hm
    refine le_trans ?_ (single_le_sum
      (f := fun i : Options U S => bit (∀ j : ↥S, P o j.val (i j).val))
      (fun _ _ => bit_nn _) (mem_univ (fun s => ⟨i s,hi s⟩)))
    exact bit_mono fun _ => hp
  rw [seen,bit_false hh]
  exact sum_nonneg fun _ _ => bit_nn _

theorem options (h : ∀ i : Options U S,
    μ (fun o => bit (∀ j : ↥S, P o j.val (i j).val)) ≤ ∏ j, w j.val (i j).val) :
    μ (seen (marked U P) S) ≤ ∏ s ∈ S, ∑ z ∈ U s, w s z := by
  refine (μ.mono (option_sum U P S)).trans ?_
  rw [μ.total (fun (i : Options U S) o => bit (∀ j : ↥S, P o j.val (i j).val))]
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  have he (s : Spot C) : ∑ z ∈ U s, w s z = ∑ z : ↥(U s), w s z :=
    (Finset.sum_attach (U s) (w s)).symm
  simp_rw [he]
  rw [← Finset.prod_attach,← Fintype.prod_sum (κ := fun s : ↥S => ↥(U s.val))
    (f := fun s z => w s.val z.val)]
  rfl

end AH.Veil
