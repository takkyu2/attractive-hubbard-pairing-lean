module

public import Pairing.SelectClass
public import Pairing.RoadReflect

/-! # Identify the owner of an observed change from a family of separated paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝕜" => ({Bin.first (A b),Bin.first (A b)+1} : Finset ℕ)
local notation "𝒫₁" => (fun i => site δ (fun j => Bin.first (A j)) (α i) (words i))
local notation "𝓖" => flags T A φ
variable {V : X → Prop}

namespace EndBits
variable (h : EndBits δ T A φ V α words)
    (hs : ∀ j k, j ≠ k → clear δ (first A) (α j) (α k) (words j) (words k))
    (r : Ribbon S A L)

include h r hs
theorem exclusive (hv : V (𝒫₁ i k)) (hk : k ∈ 𝕜) :
    (𝓖 b (𝒫₁ i k) false ↔ 𝒫₁ i k = 𝒫₁ i (A b).first) ∧
    (𝓖 b (𝒫₁ i k) true ↔ 𝒫₁ i k = 𝒫₁ i ((A b).first+1)) := by
  have hx {l : ℕ} (hl : l ∈ 𝕜) :
      (∃ j, 𝒫₁ j l = 𝒫₁ i k) ↔ 𝒫₁ i k = 𝒫₁ i l := by
    constructor
    · rintro ⟨j,hj⟩
      by_cases he : i = j
      · subst j; exact hj.symm
      exact ((hs _ _ he).several (rank_first r) hk hl hj.symm).elim
    exact fun he => ⟨i,he.symm⟩
  exact ⟨(h b _ hv).1.trans (hx (by simp)),(h b _ hv).2.trans (hx (by simp))⟩

omit hs in
theorem moving (hv : V y) (hc : varies (𝓖 b) y) :
    ∃ j, words j b ≠ none ∧ ∃ k ∈ 𝕜, y = 𝒫₁ j k := by
  by_contra hn
  apply hc
  obtain ⟨h₁,h₂⟩ := h b _ hv
  refine h₁.trans (Iff.trans ?_ h₂.symm)
  apply exists_congr
  intro j
  by_cases h₀ : words j b = none
  · rw [fixed_step (δ := δ) (x := α j) (k := (A b).first+1) (rank_first r) h₀ (by simp)]
  exact iff_of_false (fun he => hn ⟨j,h₀,_,mem_insert_self ..,he.symm⟩)
    (fun he => hn ⟨j,h₀,_,mem_insert_of_mem (mem_singleton_self _),he.symm⟩)

theorem visible_move (hs₀ : Simple δ) (hw : words i b ≠ none)
    (hk : k ∈ 𝕜) (hv : V (𝒫₁ i k)) : varies (𝓖 b) (𝒫₁ i k) := by
  have hn := site_changes (x := α i) hs₀ (rank_first r) hw
  obtain ⟨h₁,h₂⟩ := h.exclusive hs r hv hk
  intro ha
  have he := h₁.symm.trans (ha.trans h₂)
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact hn (he.mp rfl)
  exact hn (he.mpr rfl).symm

end EndBits

end AH.Census.Group.Heat.Motion.Passage
