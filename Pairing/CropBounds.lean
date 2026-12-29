module

public import Pairing.CropBoth

/-! # Extending the cropped segment to stationary cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

structure Guarded (A : σ → Placed n X) (u w : Fin (n+1)) (i j : σ) : Prop where
  ride : Ride A i j
  early : during A u w i
  late : during A u w j
  prior : ∀ a, Ride A a i → during A u w a → a ≠ i → ¬relocates A a
  later : ∀ a, Ride A j a → during A u w a → a ≠ j → ¬relocates A a

variable (hp : Progress A) (h : Guarded A u w i j)
include hp h

theorem Guarded.before (s : Ride A k i) (d : during A u w k) :
    (A k).enters.2 = (A i).enters.2 :=
  Ride.before hp s fun a ha hb => h.prior a hb (d.between hp h.early ha hb)

theorem Guarded.after (s : Ride A j k) (d : during A u w k) :
    (A j).leaves.2 = (A k).leaves.2 :=
  Ride.after hp s fun a ha hb => h.later a ha (h.late.between hp d ha hb)

theorem Guarded.enclosed (g : Tiled R L A) (hz : withinSites A Z i j) : enclosed A u w Z i := by
  intro a ha hd
  by_cases h₁ : a = i
  · subst a
    exact hz i .refl h.ride
  rcases ha with ha|ha
  · have hb := sameRide.trans g (.inr ha) (.inl h.ride)
    rcases hb with hb|hb
    · exact hz a ha hb
    by_cases h₂ : a = j
    · subst a; exact hz j h.ride .refl
    have he : (A a).enters.2 = (A a).leaves.2 := of_not_not (h.later a hb hd h₂)
    have hy := (hz j h.ride .refl).2
    rw [h.after hp hb hd] at hy
    exact ⟨he.symm ▸ hy,hy⟩
  have he : (A a).enters.2 = (A a).leaves.2 := of_not_not (h.prior a ha hd h₁)
  have hx := (hz i .refl h.ride).1
  rw [← h.before hp ha hd] at hx
  exact ⟨hx,he ▸ hx⟩

theorem Guarded.endpoints {m : ℕ} {f : Fin (m+2) → σ}
    (g : Tiled R L A) (t : TraceTo A u w Z i m f) :
    (A (f 0)).enters.2 = (A i).enters.2 ∧
    (A (f (Fin.last (m+1)))).leaves.2 = (A j).leaves.2 ∧ ∃ a, f a = j := by
  obtain ⟨a,ha⟩ := t.contains
  have h₁ : Ride A (f 0) i := ha ▸ t.row.prefix a
  have h₂ := (t.visits g hp (j := j)).mpr ⟨.inl h.ride,h.late⟩
  obtain ⟨b,hb⟩ := h₂
  have h₃ : Ride A j (f (Fin.last (m+1))) := hb ▸ t.row.suffix b
  exact ⟨h.before hp h₁ ((t.visits g hp).mp ⟨0,rfl⟩).2,
    (h.after hp h₃ ((t.visits g hp).mp ⟨Fin.last _,rfl⟩).2).symm,b,hb⟩

end AH.Wick.Clock
