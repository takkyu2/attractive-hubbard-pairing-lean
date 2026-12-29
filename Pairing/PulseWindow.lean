module

public import Pairing.PhotoMarks
public import Pairing.Strand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A physical move defined by a window of the two clocks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "φ" => projected e S T

/-- The sites are ordered by arrival and departure. Pin values do not
enter the choice of the two spanning intervals. -/
def Jump (e : J ↪ X) (S : Finset (Coord n)) (T : Record X (side n)) (b : Bin n)
    (j k : J) (h i : ℕ) (z : Block X I n) : Prop :=
  ∃ (l r l' r' : ℕ) (hb : Straight b) (hw : Window b (projected e S T) j k l r l' r'),
    max l l' = i ∧ i+h+1 ≤ min r r' ∧
    z = .move (fineSpan I (e j) hb hw.a.lt hw.a.bound) (fineSpan I (e k) hb hw.d.lt hw.d.bound)

local notation "W₀" => Jump e S T b j k h i z

theorem realize (I : Type) [Fintype I] (hb : Straight b) (hi : i ∈ choices b φ j k h) :
    ∃ z : Block X I n, Jump e S T b j k h i z := by
  obtain ⟨l,r,l',r',hw,he,hl⟩ := choice_iff.mp hi
  exact ⟨_,l,r,l',r',hb,hw,he,hl,rfl⟩

theorem Jump.unique (f : W₀) (g : Jump e S T b j k h i z') : z = z' := by
  obtain ⟨_,_,_,_,_,hw,he,_,rfl⟩ := f
  obtain ⟨_,_,_,_,_,hw',he',_,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hw.unique hw' (he.trans he'.symm)
  rfl

theorem Jump.same (f : W₀) (hs : b.indices ⊆ S) (g : sameClock T T') :
    Jump e S T' b j k h i z := by
  obtain ⟨l,r,l',r',hb,hw,he,hl,hz⟩ := f
  exact ⟨l,r,l',r',hb,(window_iff hs g).mp hw,he,hl,hz⟩

theorem Jump.window (f : W₀) : i ∈ choices b φ j k h := by
  obtain ⟨l,r,l',r',_,hw,he,hl,_⟩ := f
  exact choice_iff.mpr ⟨l,r,l',r',hw,he,hl⟩

theorem Jump.sites (f : W₀) : z.enters.2 = e k ∧ z.leaves.2 = e j := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := f
  exact ⟨rfl,rfl⟩

theorem Jump.start (f : W₀) : ∃ v, z.lower.lo = pinSlot X I v ∧ Wire.zIndex n v ∈ b.indices := by
  obtain ⟨_,_,l',_,_,hw,_,_,rfl⟩ := f
  refine ⟨b.stage l',rfl,?_⟩
  simpa [Bin.stage] using b.slot_mem (hw.d.lt.trans hw.d.bound)

theorem Jump.move (f : W₀) : ∃ a d, z = .move a d := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := f
  exact ⟨_,_,rfl⟩

theorem Jump.volume (f : W₀) (hs : b.indices ⊆ S) (hd : Simple δ)
    (hx : nextTo δ (e j) (e k)) (t U μ β : ℝ) :
    (z.tile (lines δ t U μ β T)).volume = liveAmplitude T b φ j k t β i := by
  obtain ⟨_,_,_,_,hb,hw,rfl,_,rfl⟩ := f
  obtain ⟨a,ha,hd'⟩ := hx
  exact hw.physical_overlap hb hs hd ha hd' t U μ β

end Pulse
end AH.Census.Group
