module

public import Pairing.StampGap
public import Pairing.FaceSeen

/-! # Reading an occupied seam from its adjoining bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}

variable (a : Ribbon S D L) (hf : ∀ b, frequent F c (D b) (projected e S T) L) (hj : F j = c)
    (hl : (D i).stop = u.val) (hr : (D k).first = u.val)

include a hf hj hl hr

theorem Ribbon.stamp (hc : coherent F c D Φ L) (hu : T u = none) :
    Face.copied (D i) T (e j) (Face.present I T u (e j)) ∧
    Face.copied (D k) T (e j) (Face.present I T u (e j)) := by
  obtain ⟨l,r,p,q,h₁,h₂,hp,hq,hg⟩ := a.boundary_marks hf hj hl hr
  have hv := a.where_in h₁
  have hw := a.where_in h₂
  have hne : i ≠ k := by
    rintro rfl
    omega
  have h₃ : (D i).stage l < u := by omega
  have h₄ : u < (D k).stage r := by
    have hh : u ≠ (D k).stage r := by
      intro he; rw [he,hq] at hu; contradiction
    omega
  have ho := h₃.trans h₄
  obtain ⟨rfl,_⟩ := a.seam_span hf hj hne h₁ h₂ ho hg hc hp hq
  have he : Face.present I T u (e j) = p := by
    have hh := Face.span_test (hg.pin (I := I) ho hp hq)
      (i := pinSlot X I u) (pins_strict X I h₃).le (pins_strict X I h₄)
    exact Bool.eq_iff_iff.mpr (by rw [Face.present,decide_eq_true_eq]; exact hh)
  rw [he]
  exact ⟨⟨l,h₁,hp⟩,r,h₂,hq⟩

end AH.Census.Group
