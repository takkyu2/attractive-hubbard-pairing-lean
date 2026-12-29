module

public import Pairing.FixedWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite list of possible translated boxes at each tested cell -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

variable {R : Type} {U : C → Finset R} {E : Ω → C → R → Prop}
abbrev Picks (U : C → Finset R) (S : Finset C) := (i : ↥S) → ↥(U i.val)

theorem list_bound (U : C → Finset R) (E : Ω → C → R → Prop) (S : Finset C) (o : Ω) :
    bit (∀ c ∈ S, ∃ x ∈ U c, E o c x) ≤
      ∑ f : Picks U S, bit (∀ j : ↥S, E o j.val (f j).val) := by
  by_cases h : ∀ c ∈ S, ∃ x ∈ U c, E o c x
  · have he (j : ↥S) : ∃ x ∈ U j.val, E o j.val x := h j.val j.property
    choose f hf hh using he
    refine le_trans ?_ (single_le_sum
      (f := fun g : Picks U S => bit (∀ j : ↥S, E o j.val (g j).val))
      (fun _ _ => bit_nn _) (mem_univ (fun j => ⟨f j,hf j⟩)))
    exact bit_mono fun _ => hh
  rw [bit_false h]
  exact sum_nonneg fun _ _ => bit_nn _

theorem UniformTest.choices (hq : 0 ≤ q) (hm : ∀ c, ((U c).card:ℝ) ≤ a)
    (h : ∀ S : Finset C, farSet d r S → ∀ f : Picks U S,
      μ (fun o => bit (∀ j : ↥S, E o j.val (f j).val)) ≤ q^S.card) :
    UniformTest μ d r (fun o c => ∃ x ∈ U c, E o c x) (a*q) := by
  intro S hs
  refine (μ.mono (list_bound U E S)).trans ?_
  rw [μ.total (fun f : Picks U S => fun o => bit (∀ j : ↥S, E o j.val (f j).val))]
  refine (sum_le_sum fun f _ => h S hs f).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold Picks
  rw [Fintype.card_pi,Nat.cast_prod]
  refine (prod_le_prod₀ (g := fun _ => a) (fun _ _ => Nat.cast_nonneg _) (fun j _ => ?_)).trans_eq ?_
  · exact le_trans (le_of_eq (congrArg Nat.cast (Fintype.card_coe (U j.val)))) (hm j.val)
  rw [prod_const,card_univ,Fintype.card_coe]

end AH.Veil
