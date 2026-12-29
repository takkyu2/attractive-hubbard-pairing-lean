module

public import Pairing.CrossStaged
public import Pairing.PileAccount
import Mathlib.Tactic.Positivity

/-! # From local accounts to a bound on a product of observations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


def Paid (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V : Finset X) {κ : Type} [Fintype κ]
    (v w' : κ → Fin (side n)) (x y : κ → X) (g : Record X (side n) → ℝ) (p : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (W : Ω → Point X I (side n) → Prop)
      (fee score : Ω → Record X (side n) → ℝ),
    Account δ t U μ β H i G M K L a k D R S B V (posts I w' y) (posts I v x) W fee score p ∧
    ∀ T, 0 ≤ g T ∧ g T ≤ ∑ o, score o T

variable {C : Type} [Fintype C] [Nonempty C] {κ : C → Type} [∀ c, Fintype (κ c)]
    {S B : C → Finset (Label m X)} {V : C → Finset X}
    {v w' : ∀ c, κ c → Fin (side n)} {x y : ∀ c, κ c → X}
    {g : C → Record X (side n) → ℝ} {p : C → ℝ}
local notation "𝓑" => Bounds δ t U μ β ν H b' R L h₀ a m k D
local notation "𝓟" => Paid δ t U μ β H i G M K L a k D R

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
include b hg hd

theorem Bounds.products (hp : ∀ c, 𝓟 (S c) (B c) (V c) (v c) (w' c) (x c) (y c) (g c) (p c)) :
    ∑ T, (∏ c, g c T) * original δ t U μ β i T ≤
      (∏ c, p c) * crossings δ t U μ β i (row v) (row w') (row x) (row y) := by
  choose Ω F W fee score hs using hp
  let _ : ∀ c, Fintype (Ω c) := F
  apply le_trans _ (b.integrate hg hd (fun c => (hs c).1))
  refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun c _ => ((hs c).2 T).1) fun c _ => ((hs c).2 T).2) ?_
  exact mul_nonneg (b.hm _) (sq_nonneg _)

theorem Bounds.uniform (hp : ∀ c, 𝓟 (S c) (B c) (V c) (v c) (w' c) (x c) (y c) (g c) (p c))
    (hn : ∀ c, 0 ≤ p c) (hs : stageBudget δ t U μ β i (side n))
    (hu : Function.Injective (row v)) (hw : Function.Injective (row w'))
    (ht : ∀ j l, row v j ≠ row w' l) :
    ∑ T, (∏ c, g c T) * original δ t U μ β i T ≤
      (∏ c, p c * 16^Fintype.card (κ c)) * (2*Z δ t U μ β) := by
  refine (b.products hg hd hp).trans ((mul_le_mul_of_nonneg_left
    (hs.pay hu hw ht _ _) (prod_nonneg fun c _ => hn c)).trans_eq ?_)
  rw [Fintype.card_sigma,prod_mul_distrib,← prod_pow_eq_pow_sum,mul_comm (2*Z ..),← mul_assoc]

end AH.Sweep.Panel.Collection
