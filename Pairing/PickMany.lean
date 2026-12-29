module

public import Pairing.PickPair
import Mathlib.Tactic.Positivity

/-! # Many distinct marks in a prescribed cell with the exact binomial choice factor -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {Y P V : C → Finset X}
    {S B : C → Finset (Label m X)}
    {a₁ a₂ z₀ : Fin (side n)} {p : C → X → ℝ}
    {E E' : Finset (Record X (side n))} {φ : C → X → Record X (side n) → ℝ}
    {θ r q A : ℝ} {s : C → ℝ} {d : ℕ} [NeZero d]
local notation "𝓦" => original δ t U μ β i
local notation "Z₀" => Z δ t U μ β

open Census.Group.Excess Census.Group.Heat

omit [AddCommGroup X] [Fintype X] in
theorem choose_marked (Q : Finset X) {l : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hp : Q.card * (Real.exp 1*a) ≤ (l:ℝ)/2) :
    ((Q.powersetCard l).card:ℝ)*a^l ≤ Real.exp (-(l:ℝ)/2) := by
  have he : Real.exp (-(l:ℝ)/2) = Real.exp ((l:ℝ)/2) / Real.exp (l:ℝ) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [he,le_div_iff₀ (Real.exp_pos _),mul_assoc,mul_comm (a^l),
    show Real.exp (l:ℝ) = Real.exp 1 ^ l by rw [← Real.exp_nat_mul,mul_one],← mul_pow]
  apply le_trans _ (Real.exp_le_exp.mpr hp)
  rw [← nsmul_eq_mul,← sum_const]
  let b := Real.exp 1*a
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le ha
  have h₀ : ∑ _ ∈ Q.powersetCard l, b^l = ∑ S ∈ Q.powersetCard l, ∏ _ ∈ S, b :=
    sum_congr rfl fun _ h => by rw [prod_const,(mem_powersetCard.mp h).2]
  rw [h₀]
  refine (sum_le_sum_of_subset_of_nonneg
    (show Q.powersetCard l ⊆ Q.powerset from fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1)
    (fun _ _ _ => prod_nonneg fun _ _ => hb)).trans ?_
  rw [← prod_one_add]
  apply (prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one hb)
    (fun _ _ => (add_comm _ _).le.trans (Real.add_one_le_exp b))).trans_eq
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul]

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    {π : C → ℝ} {f : C → X → Record X (side n) → Prop}
    (h : ∀ c, Witness δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (f c) q r (s c) (π c)) (hr : 0 ≤ r)
include b hg hd hy hsep hgap ht hf h hr

theorem Bounds.many {l : C → ℕ}
    (hl : ∀ c, (l c:ℝ) ≤ A) (he : E' ⊆ E)
    (hp : ∀ c, (P c).card * (Real.exp 1 * π c) ≤ (l c:ℝ)/2)
    (h₁ : ∀ T ∈ E', ∀ c, l c ≤ ((P c).filter (fun x => x ∈ Y c ∧ f c x T)).card) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, s c * Real.exp (-(l c:ℝ)/2) := by
  refine (b.pick (Ω := fun c => (P c).powersetCard (l c)) hg hd hy hsep hgap ht hf h hr
    hl he ?_).trans ?_
  · intro T hT c
    have hp := Nat.choose_pos (h₁ T hT c)
    rw [← card_powersetCard] at hp
    obtain ⟨Q,hQ₀⟩ := card_pos.mp hp
    obtain ⟨hQ,hcard⟩ := mem_powersetCard.mp hQ₀
    exact ⟨Q,mem_powersetCard.mpr ⟨hQ.trans (filter_subset ..),hcard⟩,
      fun _ hx => (mem_filter.mp (hQ hx)).2.1,hcard,fun _ hx => (mem_filter.mp (hQ hx)).2.2⟩
  have hz := Z_pos δ t U μ β
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by positivity)
  · intro c _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h c).1 (pow_nonneg (h c).2.1 _))
  intro c _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (choose_marked _ (h c).2.1 (hp c)) (h c).1

end AH.Sweep.Panel.Collection
