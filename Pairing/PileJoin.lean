module

public import Pairing.PileTicket

/-! # One ticket for the disjoint union, with the same depth and maximum diameter -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {n : ℕ} {T : Record X (side n)} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth (side n) (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "𝒜" => row A
local notation "𝒰" => collect E

open Beacon Wick.Patch
variable [Fintype C] [∀ c, Fintype (σ c)] {m k a L : ℕ} {S B : C → Finset (Label m X)}
    {i : I}

open Census.Group
variable {w D : ℕ} {G : Spectral.Grid δ (side w)} {M K : C → ℕ}
  {R : Finset (Coord n)} {f h : ∀ c, κ c → Point X I (side n)}
local notation "𝓣" => Ticket δ t U μ β i T G
local notation "𝓔" => (fun c => 𝓣 (M c) (K c) L a k D R (S c) (B c) (A c) (E c) (l c) (r c) (f c) (h c))

variable [Nonempty C]
set_option maxHeartbeats 800000 in
theorem join (hg : Collection.apart δ V) (hd : ∀ c b, c ≠ b → Disjoint (V c) (V b))
    (hi : inside V A) (h₀ : ∀ c, 𝓔 c) :
    𝓣 (∑ c, M c) (∑ c, K c) L a k D R (univ.biUnion S) (univ.biUnion B)
      𝒜 𝒰 (key l) (key r) (row f) (row h) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  refine ⟨Bundle.tiled (fun j => (h₀ j).tiled) hi hd,depth (fun j => (h₀ j).depth),
    perimeter_subset (fun j => (h₀ j).rim),?_,?_,
    isolate hg hi (fun j => (h₀ j).alone),
    spread_sum (fun j => (h₀ j).area),fun j => (h₀ j.1).tile j.2,
    charged_sum (fun j => (h₀ j).count),fun j => (h₀ j.1).regular j.2,
    strands (fun j => (h₀ j).flow),masked (fun j => (h₀ j).interior),
    clear hg hi (fun j => (h₀ j).clear),fun j => (h₀ j.1).size j.2,
    fun j => (h₀ j.1).source j.2,fun j => (h₀ j.1).target j.2,?_,?_,
    fun j => (h₀ j.1).limit j.2⟩
  · obtain ⟨z,hz⟩ := (h₀ c).pos
    exact ⟨z,mem_biUnion.mpr ⟨c,mem_univ _,hz⟩⟩
  · intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact (h₀ j).visible z hj
  · exact fun j => inner.mpr ⟨j.1,(h₀ j.1).last j.2⟩
  exact fun j => inner.mpr ⟨j.1,(h₀ j.1).first j.2⟩

end AH.Sweep.Panel.Collection
