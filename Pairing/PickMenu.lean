module

public import Pairing.PickFixed
import Mathlib.Tactic.Positivity

/-! # Counting lists of witnesses independently across separated regions -/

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

theorem Bounds.pick {Ω : C → Finset (Finset X)} {l : C → ℕ}
    (hl : ∀ c, (l c:ℝ) ≤ A) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, ∃ P ∈ Ω c, P ⊆ Y c ∧ P.card = l c ∧ ∀ j ∈ P, f c j T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, (Ω c).card * (s c * (π c)^(l c)) := by
  let ok (P : ∀ c, ↥(Ω c)) (T : Record X (side n)) :=
    ∀ c, (P c).val ⊆ Y c ∧ (P c).val.card = l c ∧ ∀ j ∈ (P c).val, f c j T
  have hn T : 0 ≤ 𝓦 T := mul_nonneg (b.hm T) (sq_nonneg _)
  have hz := Z_pos δ t U μ β
  have hw : ∑ T ∈ E', 𝓦 T ≤
      ∑ P : ∀ c, ↥(Ω c), ∑ T ∈ E'.filter (ok P), 𝓦 T := by
    simp only [sum_filter]
    rw [sum_comm (s := (univ : Finset (∀ c, ↥(Ω c))))]
    refine sum_le_sum fun T hT => ?_
    choose P hP hh using h₁ T hT
    let p : ∀ c, ↥(Ω c) := fun c => ⟨P c,hP c⟩
    have h₀ : ok p T := hh
    exact le_trans (le_of_eq (ite_eq_left (e := (0:ℝ)) h₀).symm)
      (single_le_sum (f := fun f => if ok f T then 𝓦 T else 0)
        (fun _ _ => by split; exact hn _; exact le_rfl) (mem_univ p))
  have hh : ∏ c, (Ω c).card * (s c * (π c)^(l c)) =
      ∑ _ : ∀ c, ↥(Ω c), ∏ c, s c * (π c)^(l c) := by
    rw [prod_mul_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod]
    simp only [Fintype.card_coe]
  rw [hh,mul_sum]
  apply hw.trans
  apply sum_le_sum
  intro P _
  rcases (E'.filter (ok P)).eq_empty_or_nonempty with hE|⟨T,hT⟩
  · rw [hE,sum_empty]
    refine mul_nonneg (by positivity) (prod_nonneg fun c _ => ?_)
    exact mul_nonneg (h c).1 (pow_nonneg (h c).2.1 _)
  have hp := (mem_filter.mp hT).2
  refine (b.selected (P := fun c => (P c).val) hg hd hy hsep hgap ht hf h hr
    (fun c => (hp c).1) (fun c => by rw [(hp c).2.1]; exact hl c)
    ((filter_subset ..).trans he) (fun _ hx c => ((mem_filter.mp hx).2 c).2.2)).trans_eq ?_
  congr 1
  exact prod_congr rfl fun c _ => by rw [(hp c).2.1]

end AH.Sweep.Panel.Collection
