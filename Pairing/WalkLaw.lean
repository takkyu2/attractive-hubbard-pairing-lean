module

public import Pairing.WordReplay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact one-jump Poisson subprobabilities and the free walk on all scripts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I ι ρ B : Type} [AddCommGroup X] {δ : I → X}
  {D : B → Bin n} {x : ι → X}

variable [Fintype I] {τ u : ℝ} {S : Finset (Coord n)}
local notation "d₀" => (Fintype.card I : ℝ)
local notation "Δ" => duration S τ

def poisson (u : ℝ) (v : Option (Dir I)) :=
  Real.exp (-(2*d₀)*u) * if v = none then 1 else u

theorem poisson_nn (hu : 0 ≤ u) (v : Option (Dir I)) : 0 ≤ poisson u v :=
  mul_nonneg (Real.exp_pos _).le (by split <;> positivity)

theorem poisson_sum (I : Type) [Fintype I] (u : ℝ) :
    ∑ v : Option (Dir I), poisson u v ≤ 1 := by
  simp only [poisson,Fintype.sum_option,reduceCtorEq,ite_false,ite_true,mul_one,
    sum_const,card_univ,dir_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,neg_mul,Real.exp_neg]
  have hh := Real.add_one_le_exp (2*(Fintype.card I:ℝ)*u)
  have he := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Real.exp_pos (2*(Fintype.card I:ℝ)*u)).le)
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at he
  linarith only [he]

variable [Fintype B] {v : Word B I}

def wordMass (D : B → Bin n) (τ : ℝ) (v : Word B I) :=
  ∏ b, poisson (duration (D b).indices τ) (v b)

theorem word_nn (hτ : 0 ≤ τ) : 0 ≤ wordMass D τ v :=
  prod_nonneg fun _ _ => poisson_nn (by unfold duration dt; positivity) _

theorem word_sum (I : Type) [Fintype I] (D : B → Bin n) (hτ : 0 ≤ τ) :
    ∑ v : Word B I, wordMass D τ v ≤ 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum (κ := fun _ : B => Option (Dir I))
    (f := fun b => poisson (duration (D b).indices τ))]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ =>
    poisson_nn (by unfold duration dt; positivity) _) (fun _ _ => poisson_sum I _)

theorem word_factor (hp : fills S D) :
    wordMass D τ v = Real.exp (-(2*d₀)*Δ) *
      ∏ b, (if v b = none then 1 else duration (D b).indices τ) := by
  simp only [wordMass,poisson,prod_mul_distrib,← Real.exp_sum,← mul_sum,hp.duration]

variable [Fintype ι] {s : Scripts ι B I}

def fleet (D : B → Bin n) (τ : ℝ) (s : Scripts ι B I) := ∏ i, wordMass D τ (s i)

theorem fleet_nn (hτ : 0 ≤ τ) : 0 ≤ fleet D τ s := prod_nonneg fun _ _ => word_nn hτ

theorem fleet_sum (ι I : Type) [Fintype ι] [Fintype I] (D : B → Bin n) (hτ : 0 ≤ τ) :
    ∑ s : Scripts ι B I, fleet D τ s ≤ 1 := by
  unfold fleet
  rw [← Fintype.prod_sum (κ := fun _ : ι => Word B I) (f := fun _ => wordMass D τ)]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => word_nn hτ) (fun _ _ => word_sum I D hτ)

variable {J : Type} [Nonempty J] {e : J ↪ X}

omit [Fintype I] in
theorem leap_prod :
    leapMass D (replay e δ D x s) τ =
    ∏ i, ∏ b, (if s i b = none then 1 else duration (D b).indices τ) := by
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_of_injective (@Subtype.val _ (fun a : ι × B => s a.1 a.2 ≠ none))
    Subtype.val_injective _ _ ?_ ?_
  · intro a ha
    exact ite_eq_left (of_not_not fun h => ha ⟨⟨a,h⟩,rfl⟩)
  intro a
  exact (ite_eq_right a.property).symm

theorem fleet_factor (hp : fills S D) :
    fleet D τ s = Real.exp (-(2*d₀)*Fintype.card ι*Δ) * leapMass D (replay e δ D x s) τ := by
  simp only [fleet,word_factor hp,prod_mul_distrib,prod_const,card_univ,leap_prod,← Real.exp_nat_mul]
  rw [show (Fintype.card ι:ℝ) * (-(2*d₀)*Δ) = -(2*d₀)*Fintype.card ι*Δ by ring]

end AH.Census.Group
