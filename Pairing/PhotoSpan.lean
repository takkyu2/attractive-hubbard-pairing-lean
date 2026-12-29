module

public import Pairing.PhotoCount
public import Pairing.PinAge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the physical time window of a static interval -/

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
local notation "𝓥" => Fin (side n)

def near (L : ℕ) (i j : 𝓥) := i.val ≤ j.val + 5*L ∧ j.val ≤ i.val + 5*L

def unchanged (T T' : Record X (side n)) (x : X) (u : 𝓥) (L : ℕ) :=
  ∀ v, near L u v → ∀ p, T v = some (x,p) ↔ T' v = some (x,p)

omit [AddCommGroup X] [Fintype X] in
theorem unchanged.symm (h : unchanged T T' x u L) : unchanged T' T x u L :=
  fun i hi b => (h i hi b).symm

theorem bracket (hs : s.BoundedBy ℛ p p) (hu : u ∈ track T s)
    {a b : 𝓥} (ha : pinSlot X I a = s.lo) (hb : pinSlot X I b = s.hi) :
    a < u ∧ u < b := by
  obtain ⟨he,h₁,h₂⟩ := (Panel.active hs (.inr s.site)).mp hu
  have hx : u ≠ a := by
    obtain ⟨i,hi,hi'⟩ := (fine_some I T).mp hs.first
    rw [← ha,pinSlot,pinSlot,stamp_inj] at hi
    intro e
    rw [hi.1,← e,he] at hi'
    contradiction
  rw [← ha] at h₁
  rw [← hb] at h₂
  exact (Sweep.slot_mem hx).mp ⟨h₁,h₂⟩

theorem length (hs : s.BoundedBy ℛ p p) (ht : (occupiedSteps T).card ≤ L)
    (hl : (track T s).card ≤ 4*L) {a b : 𝓥} (ha : pinSlot X I a = s.lo)
    (hb : pinSlot X I b = s.hi) : b.val ≤ a.val + 5*L := by
  have hx := (age_stamp I T a s.site).1
  have hy := (age_stamp I T b s.site).2
  rw [ha] at hx
  rw [hb] at hy
  have he := age_le hs (u := (s.hi,s.site)) (v := (s.lo,s.site))
    ⟨rfl,s.lt.le,le_rfl⟩ ⟨rfl,le_rfl,s.lt.le⟩
  omega

theorem around (hs : s.BoundedBy ℛ p p) (ht : (occupiedSteps T).card ≤ L)
    (hl : (track T s).card ≤ 4*L) (hu : u ∈ track T s) (hv : v ∈ track T s) :
    near L u v := by
  obtain ⟨a,ha,_⟩ := (fine_some I T).mp hs.first
  obtain ⟨b,hb,_⟩ := (fine_some I T).mp hs.last
  have h₁ := bracket hs hu ha hb
  have h₂ := bracket hs hv ha hb
  have h₃ := length hs ht hl ha hb
  unfold near
  omega

theorem preserve (hs : s.BoundedBy ℛ p p) (ht : (occupiedSteps T).card ≤ L)
    (hl : (track T s).card ≤ 4*L) (hu : u ∈ track T s) (g : sameClock T T')
    (hx : unchanged T T' s.site u L) : s.BoundedBy ℛ₂ p p := by
  obtain ⟨a,ha,ha'⟩ := (fine_some I T).mp hs.first
  obtain ⟨b,hb,hb'⟩ := (fine_some I T).mp hs.last
  have h₁ := bracket hs hu ha hb
  have h₂ := length hs ht hl ha hb
  exact g.bounded hs
    ((fine_some I T').mpr ⟨a,ha,(hx a (by unfold near; omega) p).mp ha'⟩)
    ((fine_some I T').mpr ⟨b,hb,(hx b (by unfold near; omega) p).mp hb'⟩)

end Photo
end AH.Census.Group
