module

public import Pairing.CrossPack

/-! # One density payment for a collection of experiments with common cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {κ : C → Type} [∀ c, Fintype (κ c)]
    {S B : C → Finset (Label m X)} {V : C → Finset X}
    {v w' : ∀ c, κ c → Fin (side n)} {x y : ∀ c, κ c → X}
    {g : C → Record X (side n) → ℝ} {p : C → ℝ}
local notation "𝓟" => Paid δ t U μ β H i G M K L a k D R

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
include b hg hd

variable {l u : ℕ} {r ε θ : ℝ} {d : ∀ c, κ c → X → ℝ}
    {e : Fin l ≃ (Σ c, κ c)} {A : C → ℝ}
    {P : ∀ c, (κ c → X) → (κ c → X) → Record X (side n) → ℝ}

def ratio {κ X : Type} [Fintype κ] (d : κ → X → ℝ) (x : κ → X) := ∏ j, d j (x j)

omit b hg hd [Nonempty C] in
theorem pay_ratios (hf : fundedLaw δ t U μ β i (row d ∘ e) r ε θ (side n))
    (hu : u ≤ long l 0 θ (side n))
    (hv : faceSlots u (short θ (side n)) (row v ∘ e) (row w' ∘ e)) (hA : ∀ c, 0 ≤ A c) :
    (∑ x : ∀ c, κ c → X, ∑ y : ∀ c, κ c → X,
      (∏ c, A c * ratio (d c) (x c) * ratio (d c) (y c)) *
        crossings δ t U μ β i (row v) (row w') (row x) (row y)) ≤
      (∏ c, A c) * (Z δ t U μ β * (2*r^l) + ε) := by
  have hw : Function.Injective (row w') := by
    suffices Function.Injective (row w' ∘ e) from fun a b => by
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact fun h => congrArg e (this h)
    intro j k he
    have hh := congrArg Fin.val he
    rw [hv.2 j,hv.2 k] at hh
    exact Fin.rev_injective (Fin.ext (by omega))
  let q := row d ∘ e
  let L₀ := ∏ c, A c
  have hh := hf hu hv L₀ (fun x y => L₀ * Supply.law q x * Supply.law q y)
    (prod_nonneg fun c _ => hA c) (fun _ _ => le_rfl)
  apply le_trans _ hh
  rw [← (unpack e X).sum_comp]
  apply sum_le_sum
  intro x _
  rw [← (unpack e X).sum_comp]
  apply sum_le_sum
  intro y _
  rw [crossings.packed hw e,unpacked,unpacked,prod_mul_distrib,prod_mul_distrib]
  unfold ratio
  rw [unpack_law,unpack_law]

set_option maxHeartbeats 1000000 in
theorem Bounds.common (hp : ∀ c x y, 𝓟 (S c) (B c) (V c) (v c) (w' c) x y
      (P c x y) (A c * ratio (d c) x * ratio (d c) y))
    (hf : fundedLaw δ t U μ β i (row d ∘ e) r ε θ (side n))
    (hu : u ≤ long l 0 θ (side n))
    (hv : faceSlots u (short θ (side n)) (row v ∘ e) (row w' ∘ e)) (hA : ∀ c, 0 ≤ A c) :
    ∑ T, (∏ c, ∑ x, ∑ y, P c x y T) * original δ t U μ β i T ≤
      (∏ c, A c) * (Z δ t U μ β * (2*r^l) + ε) := by
  refine le_trans ?_ (pay_ratios hf hu hv hA)
  have hh (T : Record X (side n)) := sum_products (α := fun c => κ c → X) (fun c x y => P c x y T)
  simp_rw [hh,Finset.sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun y _ => b.products hg hd (fun c => hp c (x c) (y c))

end AH.Sweep.Panel.Collection
