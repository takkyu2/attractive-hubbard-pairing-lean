module

public import Pairing.PinEdit

/-! # Involutive changes of pin values at a prescribed set of spacetime points -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore


variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {N : ℕ}

def toggle (W : Point X I N → Prop) (T : Record X N) : Record X N := fun i =>
  (T i).map fun p => (p.1, if W (pinSlot X I i,p.1) then !p.2 else p.2)

variable (W : Point X I N → Prop) (T : Record X N)

theorem toggle_at {i : Fin N} {x : X} {p : Bool} (h : T i = some (x,p)) :
    toggle W T i = some (x,if W (pinSlot X I i,x) then !p else p) := by
  simp only [toggle,h,Option.map_some]

theorem toggle_twice : toggle W (toggle W T) = T := by
  funext i
  cases h : T i with
  | none => simp [toggle,h]
  | some p =>
    obtain ⟨x,p⟩ := p
    rw [toggle_at W _ (toggle_at W T h)]
    split <;> simp

theorem toggle_inj : Function.Injective (toggle W) :=
  Function.LeftInverse.injective (toggle_twice W)

theorem toggle_clock : sameClock T (toggle W T) := by
  intro i x
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,toggle_at W T hp⟩
  rintro ⟨p,hp⟩
  have h := toggle_at W (toggle W T) hp
  rw [toggle_twice] at h
  exact ⟨_,h⟩

theorem toggle_local {χ : Point X I N → ℝ}
    (hw : ∀ z, W z → χ z = 0) : changesIn I T (toggle W T) χ := by
  intro i x p hp hn
  apply hw
  by_contra hw'
  exact hn (by rw [toggle_at W T hp,ite_eq_right hw'])

theorem toggle_pin {z : Stamp N (width X I)} {x : X} {p : Bool}
    (hp : atPin (finePins I T) z x p) :
    atPin (finePins I (toggle W T)) z x (if W (z,x) then !p else p) := by
  obtain ⟨i,rfl,hi⟩ := (fine_some I T).mp hp
  exact (fine_some I _).mpr ⟨i,rfl,toggle_at W T hi⟩

theorem toggle_span {s : Strip X I N} {p q : Bool}
    (h : s.BoundedBy (finePins I T) p q) :
    s.BoundedBy (finePins I (toggle W T))
      (if W s.left then !p else p) (if W s.right then !q else q) := by
  refine ⟨toggle_pin W T h.first,toggle_pin W T h.last,?_⟩
  intro i hi hj a ha
  obtain ⟨b,hb⟩ := ((toggle_clock W T).pin I i s.site).mpr ⟨a,ha⟩
  exact h.middle i hi hj b hb

end AH.Sweep.Panel
