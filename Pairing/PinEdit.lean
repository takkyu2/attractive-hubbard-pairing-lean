module

public import Pairing.PanelScreen

/-! # Changing pin values while retaining the clock and site of each pin -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I : Type} {N : ℕ} {T T' : Record X N}

def sameClock (T T' : Record X N) :=
  ∀ i x, (∃ p, T i = some (x,p)) ↔ (∃ p, T' i = some (x,p))

namespace sameClock
variable (g : sameClock T T')
include g

theorem swap : sameClock T' T := fun i x => (g i x).symm

theorem empty (i : Fin N) : T i = none ↔ T' i = none := by
  cases he : T i with
  | some a =>
    obtain ⟨x,p⟩ := a
    obtain ⟨q,hq⟩ := (g i x).mp ⟨p,he⟩
    simp [hq]
  | none =>
    cases hb : T' i with
    | none => simp
    | some a =>
      obtain ⟨x,p⟩ := a
      obtain ⟨q,hq⟩ := (g i x).mpr ⟨p,hb⟩
      rw [he] at hq; contradiction

variable [Fintype X] [Fintype I]

theorem same_service (I : Type) [Fintype I] : service I T = service I T' := by
  funext s
  have hh (l : Index X I) : service I T s = some l ↔ service I T' s = some l := by
    simp only [serviced,g.empty]
  cases he : service I T s with
  | some l => exact ((hh l).mp he).symm
  | none =>
    cases hf : service I T' s with
    | none => rfl
    | some l =>
      have := (hh l).mpr hf
      rw [he] at this; contradiction

theorem same_track (s : Strip X I N) : track T s = track T' s := by
  ext u
  simp only [track,mem_filter,g.empty]

variable [AddCommGroup X]

theorem same_age (I : Type) [Fintype I] : age I T = age I T' := by
  funext z
  simp only [age,ageSet,g.empty]

theorem same_lines (δ : I → X) (t U μ β : ℝ) :
    lines δ t U μ β T = lines δ t U μ β T' := by
  simp only [lines,g.same_service I]

theorem pin (I : Type) [Fintype I] (z : Stamp N (width X I)) (x : X) :
    (∃ p, atPin (finePins I T) z x p) ↔ (∃ p, atPin (finePins I T') z x p) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨i,rfl,hi⟩ := (fine_some I T).mp hp
    obtain ⟨q,hq⟩ := (g i x).mp ⟨p,hi⟩
    exact ⟨q,(fine_some I T').mpr ⟨_,rfl,hq⟩⟩
  rintro ⟨p,hp⟩
  obtain ⟨i,rfl,hi⟩ := (fine_some I T').mp hp
  obtain ⟨q,hq⟩ := (g i x).mpr ⟨p,hi⟩
  exact ⟨q,(fine_some I T).mpr ⟨_,rfl,hq⟩⟩

theorem bounded {s : Strip X I N} {p q : Bool}
    (hs : s.BoundedBy (finePins I T) p q) (hl : atPin (finePins I T') s.lo s.site p)
    (hr : atPin (finePins I T') s.hi s.site q) :
    s.BoundedBy (finePins I T') p q := by
  refine ⟨hl,hr,?_⟩
  intro i hi hi' b hb
  obtain ⟨q,hq⟩ := (g.pin I i s.site).mpr ⟨b,hb⟩
  exact hs.middle i hi hi' q hq

end sameClock

variable [Fintype X] [Fintype I] [AddCommGroup X]

def changesIn (I : Type) [Fintype I] (T T' : Record X N) (χ : Node X I N → ℝ) :=
  ∀ i x p, T i = some (x,p) → T' i ≠ some (x,p) → χ (pinSlot X I i,x) = 0

namespace changesIn

variable {χ : Node X I N → ℝ} (h : changesIn I T T' χ)
include h

theorem swap (g : sameClock T T') : changesIn I T' T χ := by
  intro i x p hp hn
  obtain ⟨q,hq⟩ := (g i x).mpr ⟨p,hp⟩
  exact h i x q hq fun he => hn (hq.trans (he.symm.trans hp))

theorem keep {z : Stamp N (width X I)} {x : X} {p : Bool}
    (hz : χ (z,x) ≠ 0) (hp : atPin (finePins I T) z x p) :
    atPin (finePins I T') z x p := by
  obtain ⟨i,rfl,hi⟩ := (fine_some I T).mp hp
  exact (fine_some I T').mpr ⟨i,rfl,of_not_not fun hn => hz (h _ _ _ hi hn)⟩

theorem affected (g : sameClock T T') (δ : I → X) (t U μ β : ℝ) (a : I)
    (u v : Node X I N) (he : spacetime δ t U μ β a T u v ≠ spacetime δ t U μ β a T' u v) :
    χ u = 0 := by
  by_contra hn
  apply he
  have hp (p : Bool) : atPin (finePins I T) u.1 u.2 p ↔ atPin (finePins I T') u.1 u.2 p :=
    ⟨h.keep hn,(h.swap g).keep hn⟩
  simp only [split_spacetime,Matrix.add_apply,backbone,Matrix.of_apply,hp,g.same_lines]

end changesIn
end AH.Sweep.Panel
