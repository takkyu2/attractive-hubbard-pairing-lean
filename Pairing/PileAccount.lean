module

public import Pairing.PileApply
public import Pairing.SumErasure

/-! # Payment for a product of local tests before any endpoints are summed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

structure Account (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V : Finset X) {κ Ω : Type} [Fintype κ] [Fintype Ω]
    (f h : κ → Point X I (side n)) (W : Ω → Point X I (side n) → Prop)
    (fee score : Ω → Record X (side n) → ℝ) (cap : ℝ) : Prop where
  cost : ∀ o T, 0 ≤ fee o T
  nn : ∀ o T, 0 ≤ score o T
  clock : ∀ o T T', sameClock T T' → fee o T = fee o T'
  total : ∀ T, ∑ o, fee o T ≤ cap
  edit : ∀ o T, 0 < score o T → ∃ p, 0 ≤ p ∧
    issued δ t U μ β H i T G M K L a k D R S B V f h (W o) p ∧
    score o T * p ≤ fee o T


variable {C : Type} [Fintype C] [Nonempty C] {κ : C → Type} [∀ c, Fintype (κ c)]
    {S B : C → Finset (Label m X)} {V : C → Finset X}
    {f h : ∀ c, κ c → Point X I (side n)} {Ω : C → Type} [∀ c, Fintype (Ω c)]
    {W : ∀ c, Ω c → Point X I (side n) → Prop}
    {fee score : ∀ c, Ω c → Record X (side n) → ℝ} {cap : C → ℝ}
local notation "𝓑" => Bounds δ t U μ β ν H b' R L h₀ a m k D
local notation "𝓕" => forced δ t U μ β i (row f) (row h)

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (u : ∀ c, Account δ t U μ β H i G M K L a k D R (S c) (B c) (V c)
      (f c) (h c) (W c) (fee c) (score c) (cap c))
include b hg hd u

theorem Bounds.point (o : ∀ c, Ω c) (T : Record X (side n)) :
    let T' := toggle (fun z => ∃ c, W c (o c) z) T
    (∏ c, score c (o c) T) * original δ t U μ β i T ≤
      (∏ c, fee c (o c) T') * 𝓕 T' := by
  intro T'
  have hp := forced_nn (f := row f) (h := row h) (δ := δ) (t := t) (μ := μ) (i := i) (b.hm T')
  by_cases ha : ∀ c, 0 < score c (o c) T
  · choose p hn he hq using fun c => (u c).edit _ _ (ha c)
    have hh := b.compare hg hd he
    refine (mul_le_mul_of_nonneg_left hh (prod_nonneg fun c _ => (ha c).le)).trans ?_
    rw [← mul_assoc,← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ hp
    exact prod_le_prod₀ (fun c _ => mul_nonneg (ha c).le (hn c))
      fun c _ => (hq c).trans_eq ((u c).clock _ _ _ (toggle_clock _ _))
  push Not at ha
  obtain ⟨c,hc⟩ := ha
  rw [prod_eq_zero (mem_univ c) (hc.antisymm ((u c).nn _ _)),zero_mul]
  exact mul_nonneg (prod_nonneg fun c _ => (u c).cost _ _) hp

theorem Bounds.integrate :
    ∑ T, (∏ c, ∑ o, score c o T) * original δ t U μ β i T ≤
      (∏ c, cap c) * ∑ T : Record X (side n), 𝓕 T := by
  simp_rw [Fintype.prod_sum (κ := Ω)]
  refine reindex_price (fun o z => ∃ c, W c (o c) z)
    (fun o T => ∏ c, fee c (o c) T) _ b.hm (b.point hg hd u) ?_
  intro T
  rw [← Fintype.prod_sum (κ := Ω) (f := fun c o => fee c o T)]
  exact prod_le_prod₀ (fun c _ => sum_nonneg fun _ _ => (u c).cost _ _)
    fun c _ => (u c).total T

end AH.Sweep.Panel.Collection
