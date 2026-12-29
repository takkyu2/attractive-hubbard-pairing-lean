module

public import Pairing.PickMenu
import Mathlib.Tactic.Positivity

/-! # Two nearby marked occupants, or one near a probe, in every selected region -/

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

open Heat.Motion
variable {l : ℕ}
local notation "d₈" => Fintype.card I
local notation "p₈" => (2*l+1)^d₈

theorem Bounds.one (P : C → Finset X) (hA : 1 ≤ A) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, ∃ x ∈ P c, x ∈ Y c ∧ f c x T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, (P c).card * (s c * π c) := by
  let Ω (c) := (P c).image fun x => ({x} : Finset X)
  refine (b.pick (Ω := Ω) (l := fun _ => 1) hg hd hy hsep hgap ht hf h hr
    (fun _ => by simpa using hA) he ?_).trans ?_
  · intro T hT c
    obtain ⟨x,hx,hx',hh⟩ := h₁ T hT c
    exact ⟨{x},mem_image.mpr ⟨x,hx,rfl⟩,singleton_subset_iff.mpr hx',
      card_singleton _,by simpa using hh⟩
  have hz := Z_pos δ t U μ β
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by positivity)
  · intro c _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h c).1 (pow_nonneg (h c).2.1 _))
  intro c _
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
    (mul_nonneg (h c).1 (h c).2.1)

theorem Bounds.probe (P : C → Finset X) (hA : 1 ≤ A) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, ∃ z ∈ P c, ∃ x ∈ Y c,
      mileage G (x-z) ≤ l ∧ f c x T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, ((P c).card * p₈ : ℕ) * (s c * π c) := by
  refine (b.one hg hd hy hsep hgap ht hf h hr (fun c => taboo G l (P c)) hA he ?_).trans ?_
  · intro T hT c
    obtain ⟨z,hz,x,hx,hg',hh⟩ := h₁ T hT c
    exact ⟨x,mem_biUnion.mpr ⟨z,hz,(mem_cube G).mpr (miles_inBox G (Nat.cast_le.mpr hg'))⟩,hx,hh⟩
  have hz := Z_pos δ t U μ β
  have hp c := mul_nonneg (h c).1 (h c).2.1
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun c _ => mul_nonneg (Nat.cast_nonneg _) (hp c)) ?_) (by positivity)
  exact fun c _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (taboo_le G)) (hp c)

theorem Bounds.nearby (P : C → Finset X) (hA : 2 ≤ A) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, ∃ x ∈ P c, x ∈ Y c ∧ f c x T ∧
      ∃ y ∈ Y c, y ≠ x ∧ mileage G (y-x) ≤ l ∧ f c y T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, ((P c).card * p₈ : ℕ) * (s c * (π c)^2) := by
  let Ω c := (P c).biUnion fun x =>
    (cube G l x).image fun y => ({y,x} : Finset X)
  refine (b.pick (Ω := Ω) (l := fun _ => 2) hg hd hy hsep hgap ht hf h hr
    (fun _ => by simpa using hA) he ?_).trans ?_
  · intro T hT c
    obtain ⟨x,hx,hx',hh,y,hy',hne,hp,hq⟩ := h₁ T hT c
    have hc : y ∈ cube G l x := (mem_cube G).mpr (miles_inBox G (Nat.cast_le.mpr hp))
    exact ⟨{y,x},mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hc,rfl⟩⟩,
      by simp [insert_subset_iff,hx',hy'],by simp [hne],by simp [hh,hq]⟩
  have hz := Z_pos δ t U μ β
  have hp c := mul_nonneg (h c).1 (sq_nonneg (π c))
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun c _ => mul_nonneg (Nat.cast_nonneg _) (hp c)) ?_) (by positivity)
  intro c _
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hp c)
  apply (card_biUnion_le ..).trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_image_le.trans (cube_le G)

end AH.Sweep.Panel.Collection
