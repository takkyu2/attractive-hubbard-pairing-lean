module

public import Pairing.TimeGate
public import Pairing.WalkLaw
import Mathlib.Tactic.Ring

/-! # Zero duration outside the time of a partial test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel


variable {n : ℕ} {X J I ι B : Type} [AddCommGroup X] [Nonempty J]
  [Fintype I] [Fintype ι] [Fintype B] {δ : I → X} {e : J ↪ X} {D : B → Bin n}
  {s : Scripts ι B I} {A : Finset B} {x : ι → X} {τ : ℝ}

def partialBins (D : B → Bin n) (A : Finset B) (b : B) : Bin n :=
  if b ∈ A then D b else ⟨(D b).start,0,Nat.zero_le _⟩

omit [Fintype B] in
theorem partialBins.time (b : B) :
    duration (partialBins D A b).indices τ = if b ∈ A then duration (D b).indices τ else 0 := by
  by_cases hb : b ∈ A
  · rw [partialBins,ite_eq_left hb,ite_eq_left hb]
  rw [partialBins,ite_eq_right hb,ite_eq_right hb,duration,Bin.size]
  simp

theorem partialBins.total : ∑ b, duration (partialBins D A b).indices τ = partTime D A τ := by
  simp_rw [time]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,partTime]

theorem partialBins.full : partialBins D univ = D := by
  funext b
  exact ite_eq_left (mem_univ b)

local notation "d₀" => (Fintype.card I : ℝ)
local notation "Δ" => partTime D A τ

theorem part_factor (hs : ∀ j b, b ∉ A → s j b = none) :
    fleet (partialBins D A) τ s =
      Real.exp (-(2*d₀)*Fintype.card ι*Δ) * leapMass D (replay e δ D x s) τ := by
  have he (j : ι) (b : B) :
      (if s j b = none then 1 else duration (partialBins D A b).indices τ) =
      (if s j b = none then 1 else duration (D b).indices τ) := by
    by_cases hb : b ∈ A
    · rw [partialBins.time,ite_eq_left hb]
    rw [ite_eq_left (hs j b hb),ite_eq_left (hs j b hb)]
  simp only [fleet,wordMass,poisson,prod_mul_distrib,← Real.exp_sum,← mul_sum,
    partialBins.total,he,prod_const,card_univ,leap_prod,← Real.exp_nat_mul]
  rw [show (Fintype.card ι:ℝ) * (-(2*d₀)*Δ) = -(2*d₀)*Fintype.card ι*Δ by ring]

end AH.Census.Group
