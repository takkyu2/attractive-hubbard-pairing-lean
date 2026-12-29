module

public import Pairing.FlatWatch

/-! # The occupations of all installed rows admit simultaneous removal -/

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
local notation "𝒟" => (fun j => Bin.first (A j))
local notation "𝕜" => ({Bin.first (A b),Bin.first (A b)+1} : Finset ℕ)
local notation "𝒫₁" => (fun i => site δ (fun j => Bin.first (A j)) (α i) (words i))
local notation "𝒪" => overlay φ layer Z
local notation "𝓕" => flags T A 𝒪
local notation "𝓖" => flags T A φ
local notation "𝓡" => portsAt δ (fun j => Bin.first (A j)) α words Z

omit [Fintype X] [Fintype I] in
theorem portsAt_iff : coveredAt (𝓡 b) y ↔ ∃ i ∈ Z, ∃ k ∈ 𝕜, y = 𝒫₁ i k := by
  constructor
  · rintro ⟨_,_,⟨i,hi,rfl,rfl⟩,hh⟩
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with h|h
    · exact ⟨i,hi,_,mem_insert_self ..,h⟩
    exact ⟨i,hi,_,mem_insert_of_mem (mem_singleton_self _),h⟩
  rintro ⟨i,hi,k,hk,rfl⟩
  exact ⟨_,_,⟨_,hi,rfl,rfl⟩,site_pair hk⟩

namespace VisibleBand
variable (h : VisibleBand δ T S A L φ τ α words layer Z)
include h

theorem outside (he : ¬coveredAt (𝓡 b) y) : 𝓕 b y = 𝓖 b y :=
  flags_congr fun _ _ ha _ => h.off_row he ha

theorem moves (hi : i ∈ Z) (hk : k ∈ 𝕜) (hv : varies (𝓕 b) (𝒫₁ i k)) : words i b ≠ none := by
  intro hn
  have ha := fixed_step (δ := δ) (x := α i) (k := (A b).first+1) (rank_first h.band) hn (by simp)
  apply hv
  rw [h.before hi hk,h.after hi hk]
  dsimp only
  rw [ha]

theorem alone (hi : i ∈ Z) (hm : words i b ≠ none) (hk : k ∈ 𝕜)
    (ha : Photo.adjacent δ (𝒫₁ i k) y) (hv : varies (𝓕 b) y) :
    y ∈ ({𝒫₁ i (A b).first,𝒫₁ i ((A b).first+1)} : Finset X) := by
  by_cases hg : coveredAt (𝓡 b) y
  · obtain ⟨j,hj,l,hl,rfl⟩ := portsAt_iff.mp hg
    by_cases he : i = j
    · subst j; exact site_pair hl
    obtain ⟨hne,hn⟩ := (h.separate i hi j hj he).2 b hm (h.moves hj hl hv) k hk l hl
    exact (ha.elim hne hn).elim
  have hs := (h.flat i hi k y ha b ((h.places i hi).2 b hm k hk)).flat
  apply False.elim
  apply hs
  rw [varies,← h.outside hg]
  exact hv

theorem edge (hi : i ∈ Z) (b : B) :
    BinEdge δ (𝓕 b) (𝒫₁ i (A b).first) (𝒫₁ i ((A b).first+1)) := by
  have hl : (A b).first ∈ ({(A b).first,(A b).first+1} : Finset ℕ) := by simp
  have hr : (A b).first+1 ∈ ({(A b).first,(A b).first+1} : Finset ℕ) := by simp
  refine ⟨(h.before hi hl).mpr rfl,(h.after hi hr).mpr rfl,(h.after hi hl).mp,
    fun hh => ((h.before hi hr).mp hh).symm,site_near h.band,?_⟩
  intro hn a ha y hy hv
  have hm : words i b ≠ none := fun h₀ => hn (fixed_step (rank_first h.band) h₀ hr).symm
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact h.alone hi hm hl hy hv
  exact h.alone hi hm hr hy hv

theorem peel : PathPeel δ 𝒟 𝓕 𝓖 α words Z := by
  intro b
  refine ⟨?_,?_,fun _ he => h.outside he⟩
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    exact h.edge hi b
  intro y hg p
  obtain ⟨i,hi,k,hk,rfl⟩ := portsAt_iff.mp hg
  rintro ⟨a,ha,⟨q,hq⟩,_,hn⟩
  exact hn (h.background.endpoint h.band (h.places i hi) hk ha hq)

end VisibleBand

end AH.Census.Group.Heat.Motion.Passage
