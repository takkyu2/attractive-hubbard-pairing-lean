module

public import Pairing.FarBill
import Mathlib.Tactic.Positivity

/-! # Distinct row costs for a simultaneous large displacement in each box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


variable {C B : Type} [Fintype C] [Nonempty C] [Fintype B] {P : Finset (B × B)}
    {V : C → Finset X} {v : B → ℝ} {p : C → ℝ} {s l : C → ↥P → Fin (side n)}
    {Z Z' : C → ↥P → Finset (Label m X)}
    {E : Finset (Record X (side n))}
local notation "𝓟" => Paid δ t U μ β H i G M K L a k D R
variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))

def apartRows {C A : Type} (s l : C → A → Fin (side n)) :=
  (∀ c d j u, s c j = s d u → c = d) ∧ (∀ c d j u, l c j = l d u → c = d) ∧
  ∀ c d j u, s c j ≠ l d u

def repeatOne {A : Type} (x : A) (_ : Unit) := x

theorem injective_constant {C A : Type} {f : C → A} (h : Function.Injective f) :
    Function.Injective (Bundle.row fun c => repeatOne (f c)) := by
  rintro ⟨c,⟨⟩⟩ ⟨d,⟨⟩⟩ he
  have hh : c = d := h he
  subst d
  rfl

include b hg hd in
theorem Bounds.flights {test : C → ↥P → X → X → Record X (side n) → Prop} {A : ℝ}
    (hp : ∀ c j, ∀ x ∈ V c, ∀ y ∈ V c, ∃ g, 𝓟 (Z c j) (Z' c j) (V c)
      (repeatOne (s c j)) (repeatOne (l c j)) (repeatOne x) (repeatOne y) g
      (p c * (v j.val.1 * v j.val.2)) ∧ ∀ T, test c j x y T → 1 ≤ g T)
    (hn : ∀ c, 0 ≤ p c) (hv : ∀ a, 0 ≤ v a) (hu : ∑ a, v a ≤ A)
    (hs : stageBudget δ t U μ β i (side n)) (hr : apartRows s l)
    (hf : ∀ T ∈ E, ∀ c, ∃ j, ∃ x ∈ V c, ∃ y ∈ V c, test c j x y T) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      (∏ c, ((V c).card:ℝ) ^ 2 * p c * A^2 * 16) * (2*AH.Z δ t U μ β) := by
  let α c := Route P (V c)
  let W (c) (j : α c) := test c j.1 j.2.1.val j.2.2.val
  have h₁ (c) (j : α c) := hp c j.1 _ j.2.1.property _ j.2.2.property
  apply (b.alternatives (κ := fun _ => Unit) (α := α) hg hd (test := W)
    (Z := fun c j => Z c j.1) (Z' := fun c j => Z' c j.1)
    (s := fun c j => repeatOne (s c j.1)) (l := fun c j => repeatOne (l c j.1))
    (u := fun _ j => repeatOne j.2.1.val) (r := fun _ j => repeatOne j.2.2.val)
    (P := fun c j => fare v (p c) j) h₁ (fun c j => fare_nn hv (hn c) j) hs
    (fun j => injective_constant fun c d => hr.1 c d _ _)
    (fun j => injective_constant fun c d => hr.2.1 c d _ _)
    (fun j a d => hr.2.2 _ _ _ _) (E := E) ?_).trans
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (Z_pos ..).le)
    refine prod_le_prod₀ (fun c _ => mul_nonneg
      (sum_nonneg fun j _ => fare_nn hv (hn c) j) (by positivity)) fun c _ => ?_
    rw [Fintype.card_unit,pow_one]
    exact mul_le_mul_of_nonneg_right (fare_sum hv (hn c) hu) (by norm_num)
  intro T hT c
  obtain ⟨j,x,hx,y,hy,hw⟩ := hf T hT c
  exact ⟨(j,⟨x,hx⟩,⟨y,hy⟩),hw⟩

end AH.Sweep.Panel.Collection
