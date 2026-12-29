module

public import Pairing.ReadToken
public import Pairing.GuardRecord

/-! # Exclude static alternatives at a moving departure -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

open Heat.Motion Heat.Motion.Passage
variable [Fintype B] {A : B → Bin n} {w w' : Word B I} {z : Slots A w}
    {z' : Slots A w'} {u : Fin (side n)} {a₀ : B}

open Pulse
variable {P' : Block X I n} {G₀ : Finset (Strip X I (side n))}
    {V : Finset (Block X I n)} {t β : ℝ}

variable {ι : Type} {Z : Finset ι} {j₀ : ι} {S' : Finset (Coord n)}
    {α : ι → X} {words : ι → Word B I} {τ : Traffic B X}
    {parts : ι → Finset (Block X I n)} {base : Finset (Block X I n)}
    {V' : Finset (Block X I n)}
local notation "P₂" => (beforeBin A δ (α j₀) (words j₀) a₀)

def Surrounds (δ : I → X) (G : Finset (Strip X I (side n))) (S : Finset (Coord n))
    (A : B → Bin n) (x : X) (w : Word B I) :=
  ∀ b, w b ≠ none → ∀ y, Photo.adjacent δ (beforeBin A δ x w b) y → encloses G S y

theorem identify_moves (hc : sameClock T T') (hr : Roster A δ α words parts Z)
    (hj : j₀ ∈ Z) (hb : words j₀ a₀ ≠ none)
    (ha : τ.allowed δ (first A) (α j₀) (words j₀))
    (hs : Screen δ T τ A base) (hl : Layout S A) (hd : Disjoint S S')
    (hv : Spread T A δ (α j₀) (words j₀) V) (hv' : Pulse.confined I S' V')
    (he : parts j₀ = V ∪ V') (hg : ∀ s ∈ G₀, uncolored I T s)
    (hy : Surrounds δ G₀ S A (α j₀) (words j₀))
    (hu : ∀ q, openHop δ T' q → (∀ s, q.leg s → s ∈ G₀) → q.valid (finePins I T') →
      q ∈ joinMoves base parts Z) : Identifies δ T' (A a₀) P₂ := by
  have hh (q) (hq : Token δ T' (A a₀) q) (hx : q.lower.site = P₂) : q ∈ V := by
    have hu' := hu q hq.active (hq.pack (hl.sub _) hc hg (by rw [hx]; exact hy _ hb)) hq.valid
    have hn : q ∉ base := by
      intro hm
      have hw := hs q hm a₀ (.inl hq.early) _ q.leg_lower q.lower.site (.inl rfl)
      rw [hx,← as_bin] at hw
      exact ha.2 _ hb _ (by unfold first; simp) hw
    have hi := (hr.owner hj ((mem_union.mp hu').resolve_left hn) hq.early).mpr hx
    rw [he] at hi
    exact (mem_union.mp hi).resolve_right (hq.early.avoids (hl.sub _) hd hv')
  intro q q' hq hq' hx hx'
  exact hv.single _ (hh _ hq hx) _ (hh _ hq' hx') _ hq.early hq'.early

end AH.Census.Group
