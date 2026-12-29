module

public import Pairing.PhotoSpan
public import Pairing.UnchangedTile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Locality under simultaneous changes of pin values and tiles -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "ℛ₂" => finePins I T'
local notation "K₁" => Tiled ℛ M A
local notation "K₂" => Tiled ℛ₂ M' A'
local notation "𝓒" => Set.range (position M A)
local notation "𝓒₂" => Set.range (position M' A')
local notation "𝓥" => Fin (side n)
local notation "h₄" => short T A L
local notation "h₅" => short T' A' L

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

omit [Fintype X] [AddCommGroup X] in
theorem occupied (g : sameClock T T') : occupiedSteps T = occupiedSteps T' := by
  ext i
  simp only [occupiedSteps,mem_filter,ne_eq,g.empty]

theorem retain (hs : seen T A x p u s) (h : K₁) (h' : K₂)
    (ht : z₀) (hl : h₄) (g : sameClock T T') (hc : 𝓒 ⊆ 𝓒₂)
    (hx : unchanged T T' x u L) : seen T' A' x p u s := by
  have he := preserve (hs.pinned h) ht (hs.bound hl) hs.2.2 g (hs.2.1.symm ▸ hx)
  exact from_column h' (hc (hs.column h)) he hs.2.1 (g.same_track s ▸ hs.2.2)

theorem local_read (h : K₁) (h' : K₂) (ht : z₀) (hl : h₄) (hl' : h₅)
    (g : sameClock T T') (hc : 𝓒 = 𝓒₂) (hx : unchanged T T' x u L) :
    agrees T T' A A' x u := by
  intro p s
  exact ⟨fun hs => retain hs h h' ht hl g hc.subset hx,
    fun hs => retain hs h' h (occupied g ▸ ht) hl' g.swap hc.symm.subset hx.symm⟩

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)}
local notation "𝒜" => display e I F c S D T L
local notation "𝒜₂" => display e I F c S D T' L

theorem restricted : seen T 𝒜 x p u s ↔
    s.BoundedBy ℛ p p ∧ allowed e F c S T L s ∧ s.site = x ∧ u ∈ track T s := by
  constructor
  · rintro ⟨⟨⟨a,ha⟩,he⟩,hx,hu⟩
    change a = Placed.quiet s p at he
    subst a
    exact ⟨ha.1,ha.2,hx,hu⟩
  rintro ⟨hs,ha,hx,hu⟩
  exact ⟨⟨⟨_,show availableBlock e F c S D T L (.quiet s p) from ⟨hs,ha⟩⟩,rfl⟩,hx,hu⟩

theorem restricted_retain (hs : seen T 𝒜 x p u s) (ht : z₀)
    (g : sameClock T T') (hx : unchanged T T' x u L) : seen T' 𝒜₂ x p u s := by
  obtain ⟨hp,ha,rfl,hu⟩ := restricted.mp hs
  exact restricted.mpr ⟨preserve hp ht ha.2.2 hu g hx,ha.transfer g,rfl,g.same_track s ▸ hu⟩

theorem restricted_read (ht : z₀) (g : sameClock T T') (hx : unchanged T T' x u L) :
    agrees T T' 𝒜 𝒜₂ x u :=
  fun _ _ => ⟨fun hs => restricted_retain hs ht g hx,
    fun hs => restricted_retain hs (occupied g ▸ ht) g.swap hx.symm⟩

theorem outside (hu : Wire.zIndex n u ∉ S) : agrees T T' 𝒜 𝒜₂ x u := by
  intro p s
  rw [restricted,restricted]
  exact iff_of_false (fun h => hu (h.2.1.2.1 _ h.2.2.2))
    (fun h => hu (h.2.1.2.1 _ h.2.2.2))

def inside (S : Finset (Coord n)) (L : ℕ) (u : 𝓥) :=
  ∀ v, near L u v → Wire.zIndex n v ∈ S

theorem restrict_read (h : K₁) (ht : z₀) (hl : h₄)
    (hc : T u = none → gate I x u ∈ 𝓒) (hx : ∃ j, F j = c ∧ e j = x)
    (hu : inside S L u) : agrees T T A 𝒜 x u := by
  intro p s
  rw [restricted]
  constructor
  · intro hs
    exact ⟨hs.pinned h,⟨hs.2.1.symm ▸ hx,
      fun _ hv => hu _ (around (hs.pinned h) ht (hs.bound hl) hs.2.2 hv),hs.bound hl⟩,hs.2⟩
  rintro ⟨hp,_,he,hv⟩
  exact from_column h (hc (mem_filter.mp hv).2.1) hp he hv

end Photo
end AH.Census.Group
