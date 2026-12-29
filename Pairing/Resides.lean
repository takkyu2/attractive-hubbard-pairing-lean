module

public import Pairing.Dominant

/-! # A unique static interval at a given time, site, and occupation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

structure Resides (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (T : Record X (side n)) (L : ℕ) (j : J) (p : Bool) (v : Coord n)
    (a : Strip X I (side n)) : Prop where
  pinned : a.BoundedBy (finePins I T) p p
  ok : allowed e F c S T L a
  site : a.site = e j
  time : (Wire.zIndex n).symm v ∈ track T a

theorem Resides.unique (ha : Resides e F c S T L j p v a)
    (hd : Resides e F c S T L j q v d) :
    a = d ∧ p = q := by
  obtain ⟨_,hl,hr⟩ := (Panel.active ha.pinned (.inr (e j))).mp ha.time
  obtain ⟨_,hl',hr'⟩ := (Panel.active hd.pinned (.inr (e j))).mp hd.time
  obtain ⟨i,hi⟩ := (a.pos_iff _).mpr ⟨hl,hr.le⟩
  obtain ⟨i',hi'⟩ := (d.pos_iff _).mpr ⟨hl',hr'.le⟩
  have he : a.pos i = d.pos i' := Prod.ext (hi.trans hi'.symm) (ha.site.trans hd.site.symm)
  obtain ⟨h₁,h₂,_⟩ := ha.pinned.collision hd.pinned he
  exact ⟨h₁,h₂⟩

theorem Resides.free (ha : Resides e F c S T L j p v a) :
    tape T v = none := (mem_filter.mp ha.time).2.1

theorem Resides.support (ha : Resides e F c S T L j p v a) : v ∈ S := by
  simpa only [Equiv.apply_symm_apply] using ha.ok.2.1 _ ha.time

def liveAt (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (j : J) (v : Coord n) : ℝ :=
  if ∃ a : Strip X I (side n), Resides e F c S T L j true v a then 1 else 0

def strength (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (j k : J) (v : Coord n) : ℝ :=
  if hh : ∃ a d : Strip X I (side n),
      Resides e F c S T L j false v a ∧ Resides e F c S T L k true v d then
    (track T hh.choose ∩ track T hh.choose_spec.choose).card
  else 0

theorem Resides.eval (ha : Resides e F c S T L j false v a)
    (hd : Resides e F c S T L k true v d) :
    strength e I F c S T L j k v = (track T a ∩ track T d).card := by
  unfold strength
  split
  · rename_i hh
    rw [(hh.choose_spec.choose_spec.2.unique hd).1,(hh.choose_spec.choose_spec.1.unique ha).1]
  rename_i hh
  exact (hh ⟨a,d,ha,hd⟩).elim

variable (e I F c S T L j k v)

theorem liveAt_range : 0 ≤ liveAt e I F c S T L j v ∧ liveAt e I F c S T L j v ≤ 1 := by
  unfold liveAt
  split <;> simp

theorem strength_nn : 0 ≤ strength e I F c S T L j k v := by
  unfold strength
  split <;> simp

theorem strength_cap : strength e I F c S T L j k v ≤ 4*L := by
  unfold strength
  split
  · rename_i hh
    have hl := hh.choose_spec.choose_spec.1.ok.2.2
    have he : (track T hh.choose ∩ track T hh.choose_spec.choose).card ≤ 4*L :=
      (card_le_card inter_subset_left).trans hl
    exact_mod_cast he
  simp

end AH.Census.Group
