module

public import Pairing.FarMod
public import Pairing.FarStep
import Mathlib.Tactic.Positivity

/-! # All choices of first and last jumps on a common mesh -/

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

open Census.Group.Heat Census.Group.Heat.Motion

def CanFly (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (Z Z' : Finset (Label m X)) (V : Finset X) (s l : Fin (side n)) (p : ℝ)
    (test : X → X → Record X (side n) → Prop) :=
  ∀ z₁ z₂ : Unit → Fin (side n), slack s l (Fintype.card X) z₁ z₂ →
    ∀ x ∈ V, ∀ y ∈ V, ∃ g, Paid δ t U μ β H i G M K L a k D R Z Z' V
      z₁ z₂ (repeatOne x) (repeatOne y) g p ∧ ∀ T, test x y T → 1 ≤ g T

local notation "T₀" => (β*scale t U)
local notation "N₀" => Fintype.card X

include b hg hd in
theorem Bounds.escapes {test : C → ↥P → X → X → Record X (side n) → Prop}
    {U₀ : B → Bin n} (h₀ : fills R U₀) (h₁ : ∀ c, (V c).Nonempty)
    (h₂ : ∀ c j, (s c j).val + 2*N₀ ≤ side n ∧ (l c j).val + 2*N₀ ≤ side n)
    (hp : ∀ c j, CanFly δ t U μ β H i G M K L a k D R (Z c j) (Z' c j) (V c) (s c j) (l c j)
      (p c * (debit I (Heat.ticks U₀ T₀ j.val.1) * debit I (Heat.ticks U₀ T₀ j.val.2))) (test c j))
    (hn : ∀ c, 0 ≤ p c) (hs : stageBudget δ t U μ β i (side n))
    (hf : ∀ T ∈ E, ∀ c, ∃ j, ∃ x ∈ V c, ∃ y ∈ V c, test c j x y T) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      (∏ c, ((V c).card:ℝ) ^ 2 * p c * (debit I H)^2 * 16) * (2*AH.Z δ t U μ β) := by
  choose f hh using h₁
  have hh' : Function.Injective f := fun c d he =>
    of_not_not fun hne => disjoint_left.mp (hd c d hne) (hh c) (he.symm ▸ hh d)
  obtain ⟨s',l',ha,hb⟩ := arrange ((⟨f,hh'⟩ : C ↪ X).trans (Fintype.equivFin X).toEmbedding) s l h₂
  have ht := b.ht
  have hu := b.hu
  have hβ := b.hβ
  exact b.flights (v := fun j => debit I (Heat.ticks U₀ T₀ j)) hg hd
    (fun c j => hp c j _ _ (hb c j)) hn
    (fun j => debit_nn _ (by unfold Heat.ticks duration dt scale; positivity))
    (debits I h₀ b.hS) hs ha hf

end AH.Sweep.Panel.Collection
