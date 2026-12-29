module

public import Pairing.ScanChanges

/-! # A local scan identifies protected transitions along each of its paths -/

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
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒟" => (fun j => Bin.first (A j))
local notation "𝒫₁" => (fun i => site δ (fun j => Bin.first (A j)) (α i) (words i))
local notation "𝓖" => flags T A φ
variable {V : X → Prop}
local notation "𝙐" => (EndBits δ T A φ V α words)
local notation "𝙒" => (BinPath δ 𝒟 𝓖 (α i) (words i))

theorem EndBits.path (h : 𝙐) (hs : (∀ j k, j ≠ k → clear δ 𝒟 (α j) (α k) (words j) (words k))) (r : 𝓔) (hv : ∀ k y, Photo.adjacent δ (𝒫₁ i k) y → V y) : 𝙒 := by
  intro b
  have hl : (A b).first ∈ ({(A b).first,(A b).first+1} : Finset ℕ) := by simp
  have hr : (A b).first+1 ∈ ({(A b).first,(A b).first+1} : Finset ℕ) := by simp
  have h₁ := h.exclusive hs r (hv _ _ (.inl rfl)) hl
  have h₂ := h.exclusive hs r (hv _ _ (.inl rfl)) hr
  refine ⟨h₁.1.mpr rfl,h₂.2.mpr rfl,h₁.2.mp,fun he => (h₂.1.mp he).symm,
    site_near r,?_⟩
  intro hn x hx y hy hm
  have hw : words i b ≠ none := fun he => hn (fixed_step (rank_first r) he hr).symm
  have he : ∃ k ∈ ({(A b).first,(A b).first+1} : Finset ℕ), 𝒫₁ i k = x := by
    simp only [mem_insert,mem_singleton] at hx
    exact hx.elim (fun he => ⟨_,hl,he.symm⟩) (fun he => ⟨_,hr,he.symm⟩)
  obtain ⟨k,hk,rfl⟩ := he
  obtain ⟨j,hj,l,hl',rfl⟩ := h.moving r (hv _ _ hy) hm
  by_cases he : i = j
  · subst j; exact site_pair hl'
  have hc := (hs _ _ he).2 _ hw hj _ hk _ hl'
  exact (hy.elim hc.1 hc.2).elim

end AH.Census.Group.Heat.Motion.Passage
