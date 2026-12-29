module

public import Pairing.PileSide

/-! # Coverage at every active fine instant for a union of closed masks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {n : ℕ} {T : Record X (side n)} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth (side n) (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => row A
local notation "𝒰" => collect E
local notation "𝒲" => marks 𝒜 𝒰 (key r)

open Beacon Wick.Patch
variable [Fintype C] [∀ c, Fintype (σ c)] {m k a L : ℕ} {S B : C → Finset (Label m X)}
    {i : I}
local notation "χ" => (fence (n := n) (I := I) (univ.biUnion S) k)
local notation "χ₀" => (fun c => fence (n := n) (I := I) (S c) k)
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

omit [∀ c, Fintype (σ c)] [AddCommGroup X] in
theorem inner {z : Point X I (side n)} :
    χ z = 0 ↔ ∃ c, χ₀ c z = 0 := by
  have hx (V : Finset (Label m X)) :
      fence V k z = 0 ↔ π₀ z ∈ V := by simp [fence]
  simp only [hx,mem_biUnion,mem_univ,true_and]

omit [∀ c, Fintype (σ c)] in
theorem depth (hp : ∀ c, deep δ T (origin Λ (A c)) (position Λ (A c)) L a (χ₀ c)) :
    deep δ T r₁ c₁ L a χ := by
  intro z hz
  obtain ⟨c,hc⟩ := inner.mp hz
  obtain ⟨f,hf,hv,hx⟩ := hp c z hc
  exact ⟨f,hf,hv,fun v h => ⟨Bundle.rows.mpr ⟨c,(hx v h).1⟩,columns.mpr ⟨c,(hx v h).2⟩⟩⟩

omit [∀ c, Fintype (σ c)] [AddCommGroup X] in
theorem masked (hp : ∀ c z, marks (A c) (E c) (r c) z → χ₀ c z = 0) :
    ∀ z, 𝒲 z → χ z = 0 := by
  intro z hz
  obtain ⟨c,hc⟩ := Bundle.marked.mp hz
  exact inner.mpr ⟨c,hp c z hc⟩

end AH.Sweep.Panel.Collection
