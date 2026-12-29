module

public import Pairing.BinPath

/-! # Removing or reinstalling a finite family preserves every other visible path -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B ι : Type} [AddCommGroup X] [Fintype B] {δ : I → X} {x y u v z : X}
    {F G H : B → X → Bool → Prop} {d : B → ℕ} {b : B} {k l : ℕ}
    {w w' : Word B I} {α : ι → X} {words : ι → Word B I} {Z : Finset ι}
local notation "𝐗" => (site δ d x w)
local notation "𝓔" => ({d b,d b+1} : Finset ℕ)

def portsAt (δ : I → X) (d : B → ℕ) (α : ι → X) (words : ι → Word B I)
    (Z : Finset ι) (b : B) (u v : X) :=
  ∃ i ∈ Z, u = site δ d (α i) (words i) (d b) ∧ v = site δ d (α i) (words i) (d b+1)

def PathPeel (δ : I → X) (d : B → ℕ) (F G : B → X → Bool → Prop)
    (α : ι → X) (words : ι → Word B I) (Z : Finset ι) :=
  ∀ b, BinPeel δ (F b) (G b) (portsAt δ d α words Z b)

namespace PathPeel
variable (h : PathPeel δ d F G α words Z)
include h

theorem seen {i : ι} (hi : i ∈ Z) : BinPath δ d F (α i) (words i) :=
  fun b => (h b).rows _ _ ⟨_,hi,rfl,rfl⟩

theorem install (ha : BinPath δ d G x w) : BinPath δ d F x w :=
  fun b => (h b).install (ha b)

theorem remove (ha : BinPath δ d F x w) (hs : ∀ i ∈ Z, x ≠ α i) :
    BinPath δ d G x w := by
  intro b
  apply (h b).remove (ha b)
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  exact ha.apart_at (h.seen hi) (hs i hi) _

theorem right_of_way (ha : BinPath δ d G x w) {i : ι} (hi : i ∈ Z)
    (hk : k ∈ 𝓔) (hl : l ∈ 𝓔) : 𝐗 k ≠ site δ d (α i) (words i) l := by
  intro he
  exact (h b).visible ((ha b).active (site_pair hk))
    ⟨_,_,⟨_,hi,rfl,rfl⟩,he.symm ▸ site_pair hl⟩

theorem uncovered (ha : BinPath δ d G x w) (hk : k ∈ 𝓔) : F b (𝐗 k) = G b (𝐗 k) :=
  (h b).same _ ((h b).visible ((ha b).active (site_pair hk)))

theorem transfer {ι' : Type} {α' : ι' → X} {words' : ι' → Word B I} {Z' : Finset ι'}
    (h' : PathPeel δ d H G α' words' Z') (ha : BinPath δ d F x w) (hs : ∀ i ∈ Z, x ≠ α i) :
    BinPath δ d H x w := h'.install (h.remove ha hs)

end PathPeel

end AH.Census.Group.Heat.Motion.Passage
