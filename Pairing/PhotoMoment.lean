module

public import Pairing.PhotoCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering interval lengths and squared intersections from snapshots -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "𝓥" => Fin (side n)

def beam (T : Record X (side n)) (z : Block X I n) (x : X) (u : 𝓥) :=
  if shows T z x true u then (1:ℝ) else 0

def ray (δ : I → X) (T : Record X (side n)) (z w : Block X I n) (r : X × X) (u : 𝓥) :=
  if shows T z r.1 false u ∧ shows T w r.2 true u ∧ nextTo δ r.1 r.2 then
    ((ticks T z ∩ ticks T w).card : ℝ) else 0

omit [AddCommGroup X] in
theorem emitted (T : Record X (side n)) (a : Strip X I (side n)) (x : X) (u : 𝓥) (p : Bool) :
    shows T (.quiet a p) x p u ↔ a.site = x ∧ u ∈ track T a := by simp [shows]

omit [AddCommGroup X] in
theorem beam_total (T : Record X (side n)) (z : Block X I n) :
    ∑ x, ∑ u, beam T z x u = diagonalTime I T z := by
  cases z with
  | quiet a p =>
    cases p
    · simp [beam,shows,diagonalTime]
    simp only [beam,emitted,ite_and,
      ← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,diagonalTime]
    simp
  | move => simp [beam,shows,diagonalTime]

theorem ray_quiet (δ : I → X) (T : Record X (side n)) (a b : Strip X I (side n))
    (r : X × X) (u : 𝓥) :
    ray δ T (.quiet a false) (.quiet b true) r u =
      if a.site = r.1 ∧ b.site = r.2 ∧ nextTo δ a.site b.site ∧
        u ∈ track T a ∩ track T b then ((track T a ∩ track T b).card : ℝ) else 0 := by
  simp only [ray,emitted,ticks,mem_inter]
  congr 1
  apply propext
  by_cases h : a.site = r.1 <;> by_cases h' : b.site = r.2 <;>
    simp [h,h',and_left_comm,and_comm]

theorem ray_total (δ : I → X) (T : Record X (side n)) (z w : Block X I n) :
    ∑ r, ∑ u, ray δ T z w r u = contact δ T z w := by
  cases z with
  | move => simp [ray,shows,contact]
  | quiet a p =>
    cases p
    case true => simp [ray,shows,contact]
    cases w with
    | move => simp [ray,shows,contact]
    | quiet b q =>
      cases q
      · simp [ray,shows,contact]
      rw [Fintype.sum_prod_type]
      simp only [ray_quiet,ite_and,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,contact]
      have eq (S : Finset 𝓥) : (univ.filter fun i => i ∈ S) = S := by ext; simp
      simp only [← sum_filter,eq,sum_const,nsmul_eq_mul,sq]

end Photo
end AH.Census.Group
