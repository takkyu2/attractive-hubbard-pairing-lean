module

public import Pairing.PanelDecay
public import Pairing.PanelTrack

/-! # Elapsed active time on a row or a column, including the pin rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {s d : Strip X I N} {u v : Node X I N} {p q : Bool}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T


def ageSet (I : Type) [Fintype I] (T : Record X N) (i : Stamp N (width X I)) :=
  univ.filter fun k => T k = none ∧ gateSlot k (Sum.inr 0 : Index X I) < i

def age (I : Type) [Fintype I] (T : Record X N) (u : Node X I N) :=
  (ageSet I T u.1).card

def onSpan (s : Strip X I N) (u : Node X I N) :=
  u.2 = s.site ∧ s.lo ≤ u.1 ∧ u.1 ≤ s.hi

omit [AddCommGroup X] in
theorem on_pos (s : Strip X I N) (i : s.Idx) : onSpan s (s.pos i) :=
  ⟨rfl,(s.loc i).1.le,(s.loc i).2⟩

omit [AddCommGroup X] in
theorem on_owns (h : s.owns p q u) : onSpan s u := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨i,rfl⟩
  · exact ⟨rfl,le_rfl,s.lt.le⟩
  · exact ⟨rfl,s.lt.le,le_rfl⟩
  exact on_pos _ _

theorem age_le (h : s.BoundedBy ℛ p q) (hu : onSpan s u) (hv : onSpan s v) :
    age I T u ≤ age I T v + (track T s).card := by
  refine (card_le_card ?_).trans (card_union_le (ageSet I T v.1) (track T s))
  intro k hk
  obtain ⟨_,hk,hk'⟩ := mem_filter.mp hk
  by_cases he : gateSlot k (Sum.inr 0 : Index X I) < v.1
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hk,he⟩)
  refine mem_union_right _ ((active h (Sum.inr 0)).mpr ⟨hk,?_,hk'.trans_le hu.2.2⟩)
  refine lt_of_le_of_ne (hv.2.1.trans (not_lt.mp he)) ?_
  obtain ⟨i,hi,hh⟩ := (fine_some I T).mp h.first
  rw [← hi,pinSlot,gateSlot,Ne,stamp_inj]
  rintro ⟨rfl,_⟩
  rw [hk] at hh
  contradiction

omit [AddCommGroup X] in
theorem track_le (T : Record X N) (s : Strip X I N) (p : Bool) :
    (track T s).card = (foot I T (.quiet s p)).card := by
  rw [quiet_foot,card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]

theorem meet {r : ℝ} (h : Piece.regular r ((Placed.move s d).tile Λ)) :
    ∃ i j, Λ (s.pos i) (d.pos j) ≠ 0 := by
  by_contra! he
  have hp : 0 < overlap ((Λ).submatrix s.pos d.pos) := h.2.1
  simp only [overlap,Matrix.submatrix_apply,he,sum_const_zero,lt_self_iff_false] at hp

end AH.Sweep.Panel
