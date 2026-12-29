module

public import Pairing.BinPeel
public import Pairing.NameFlow

/-! # Propagation of protected transitions through an ordered word -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B ι : Type} [AddCommGroup X] [Fintype B] {δ : I → X} {x y u v z : X}
    {F G H : B → X → Bool → Prop} {d : B → ℕ} {b : B} {k l : ℕ}
    {w w' : Word B I} {α : ι → X} {words : ι → Word B I} {Z : Finset ι}
local notation "𝐗" => (site δ d x w)
local notation "𝐘" => (site δ d y w')
local notation "𝓔" => ({d b,d b+1} : Finset ℕ)
local notation "𝓢" => ({𝐗 (d b),𝐗 (d b+1)} : Finset X)

def BinPath (δ : I → X) (d : B → ℕ) (F : B → X → Bool → Prop) (x : X) (w : Word B I) :=
  ∀ b, BinEdge δ (F b) (site δ d x w (d b)) (site δ d x w (d b+1))

theorem site_no_bin (h : ¬∃ b, d b = k) :
    𝐗 (k+1) = 𝐗 k := by
  have he : before d (k+1) = before d k := by
    ext b
    simp only [before,mem_filter,mem_univ,true_and]
    have : d b ≠ k := fun hx => h ⟨b,hx⟩
    omega
  rw [site,he]; rfl

theorem site_pair (hk : k ∈ 𝓔) : 𝐗 k ∈ 𝓢 := by
  simp only [mem_insert,mem_singleton] at hk ⊢
  rcases hk with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

namespace BinPath
variable (h : BinPath δ d F x w) (g : BinPath δ d F y w')
include h g

theorem apart_at (hne : x ≠ y) (k : ℕ) : 𝐗 k ≠ 𝐘 k := by
  induction k with
  | zero => simpa [site,before,walked] using hne
  | succ k ih =>
    by_cases hb : ∃ b, d b = k
    · obtain ⟨b,rfl⟩ := hb
      intro he
      have hh := g b
      rw [← he] at hh
      exact ih ((h b).injective hh)
    rw [site_no_bin hb,site_no_bin hb]
    exact ih

theorem same_at (he : x = y) (k : ℕ) : 𝐗 k = 𝐘 k := by
  induction k with
  | zero => simp [site,before,walked,he]
  | succ k ih =>
    by_cases hb : ∃ b, d b = k
    · obtain ⟨b,rfl⟩ := hb
      have hh := g b
      rw [← ih] at hh
      exact (h b).unique hh
    rw [site_no_bin hb,site_no_bin hb]
    exact ih

theorem separated (hne : x ≠ y) (hk : k ∈ 𝓔) (hl : l ∈ 𝓔) : 𝐗 k ≠ 𝐘 l := by
  intro he
  have hg := (h b).separate (g b) (h.apart_at g hne (d b))
  exact disjoint_left.mp hg (site_pair hk) (he.symm ▸ site_pair hl)

theorem arrive (hne : x ≠ y) (hx : dest δ w = u-x) (hy : dest δ w' = v-y) : u ≠ v := by
  rw [← final_position d hx,← final_position d hy]
  exact h.apart_at g hne _

end BinPath

end AH.Census.Group.Heat.Motion.Passage
