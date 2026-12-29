module

public import Pairing.CubeShell
import Mathlib.Tactic.Linarith

/-! # Covering actual occupied points by plane shadows of three-dimensional balls -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

def trace (F : Site n → Cell n) (x : Cell n) (l : ℕ) :=
  ∃ z, gap (F z) x ≤ 3*l

def shade (F : Site n → Cell n) (x : Cell n) (l : ℕ) :=
  if h : trace F x l then disk h.choose (6*l) else ∅

def border (F : Site n → Cell n) (x : Cell n) (l : ℕ) :=
  if h : trace F x l then (strip h.choose l).image F else ∅

def Lower (F : Site n → Cell n) := ∀ x y, dist x y ≤ gap (F x) (F y)
def Upper (F : Site n → Cell n) := ∀ x y, gap (F x) (F y) ≤ 16*dist x y

theorem covered (h : Lower F) (hx : gap (F c₀) x ≤ 3*l) : c₀ ∈ shade F x l := by
  have hu : trace F x l := ⟨c₀,hx⟩
  rw [shade,dite_eq_left hu]
  apply mem_disk.mpr
  apply (h _ _).trans
  exact (triangle _ x _).trans ((Nat.add_le_add hu.choose_spec
    ((reverse x _).trans_le hx)).trans (by omega))

theorem shade_near (h : Upper F) (hx : c₀ ∈ shade F x l) :
    gap (F c₀) x ≤ 99*l := by
  by_cases he : trace F x l
  · rw [shade,dite_eq_left he] at hx
    have hh := h he.choose c₀
    rw [reverse] at hh
    exact (triangle _ (F he.choose) _).trans (by
      have := mem_disk.mp hx
      have := he.choose_spec
      omega)
  simp [shade,he] at hx

theorem border_near (h : Upper F) (hy : y ∈ border F x l) (hl : 0 < l) :
    gap y x ≤ 147*l := by
  by_cases he : trace F x l
  · rw [border,dite_eq_left he] at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hh := h he.choose z
    rw [reverse] at hh
    exact (triangle _ (F he.choose) _).trans (by
      have := strip_near hz
      have := he.choose_spec
      omega)
  simp [border,he] at hy

theorem border_card (F : Site n → Cell n) (x : Cell n) (hl : 0 < l) :
    (border F x l).card ≤ 2548*l := by
  unfold border
  split
  · exact card_image_le.trans (strip_card _ hl)
  simp

theorem border_mem (h : Detour.rim (shade F x l) e) (he : dist e.1 c₀ ≤ 2) :
    F c₀ ∈ border F x l := by
  by_cases ht : trace F x l
  · rw [shade,dite_eq_left ht] at h
    rw [border,dite_eq_left ht]
    exact mem_image_of_mem _ (rim_strip h he)
  simp [shade,Detour.rim,ht] at h

end AH.Cubic
