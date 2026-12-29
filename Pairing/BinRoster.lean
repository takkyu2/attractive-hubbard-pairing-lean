module

public import Pairing.BinTrip

/-! # Completeness of a closed enrollment can be imposed entirely on its background -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B C ι : Type} [AddCommGroup X] [Fintype B] [Fintype C]
  {δ : I → X} {x y x' y' : X} {p : Bool → X} {s s' : Option Bool}
  {F G H : B → X → Bool → Prop} {F' G' H' : C → X → Bool → Prop}
  {d : B → ℕ} {d' : C → ℕ} {v v' : Trip X B C I}
  {α γ : ι → X} {q : ι → Option Bool} {tr : ι → Trip X B C I} {Z : Finset ι}
local notation "𝓡" => BinTrip δ d d' F F' p
local notation "𝓖" => BinTrip δ d d' G G' p

structure TripPeel (δ : I → X) (d : B → ℕ) (d' : C → ℕ)
    (F : B → X → Bool → Prop) (F' : C → X → Bool → Prop)
    (G : B → X → Bool → Prop) (G' : C → X → Bool → Prop)
    (p : Bool → X) (α γ : ι → X) (q : ι → Option Bool) (tr : ι → Trip X B C I)
    (Z : Finset ι) : Prop where
  early : PathPeel δ d F G α (fun i => (tr i).2.2.1) Z
  late : PathPeel δ d' F' G' (fun i => (tr i).2.1) (fun i => (tr i).2.2.2) Z
  rows : ∀ i ∈ Z, BinTrip δ d d' F F' p (α i) (γ i) (q i) (tr i)

namespace TripPeel
variable (h : TripPeel δ d d' F F' G G' p α γ q tr Z)
include h

theorem install (h₀ : 𝓖 x y s v) : 𝓡 x y s v :=
  ⟨h.early.install h₀.early,h.late.install h₀.late,h₀.left,h₀.right,h₀.mid,h₀.clear⟩

theorem remove (ha : 𝓡 x y s v) (hs : ∀ i ∈ Z, x ≠ α i) : 𝓖 x y s v :=
  ⟨h.early.remove ha.early hs,h.late.remove ha.late
    (fun i hi => (ha.distinct (h.rows i hi) (hs i hi)).2.1),ha.left,ha.right,ha.mid,ha.clear⟩

theorem avoids [Nonempty B] (h₀ : 𝓖 x y s v) {i : ι} (hi : i ∈ Z) : x ≠ α i := by
  intro he
  obtain ⟨b⟩ := ‹Nonempty B›
  exact (h.early.right_of_way h₀.early hi (b := b) (k := d b) (l := d b)
    (by simp) (by simp)) ((h.early.install h₀.early).same_at (h.early.seen hi) he _)

theorem open_row {z : Bool} (ha : 𝓡 x y (some z) v) {i : ι} (hi : i ∈ Z) (hq : q i = some z) :
    x = α i := by
  have hg := (h.rows _ hi).mid
  rw [hq] at hg
  have he : v.1 = (tr i).1 := ha.mid.1.trans hg.1.symm
  exact of_not_not fun hn => (ha.distinct (h.rows i hi) hn).1 he

end TripPeel

end AH.Census.Group.Heat.Motion.Passage
