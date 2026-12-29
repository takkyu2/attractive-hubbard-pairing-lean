module

public import Pairing.CubeView
import Mathlib.Tactic.Linarith

/-! # A shared obstacle set for a pair of projected routes -/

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

def stain (u : E → Cell n) (W : Finset E) := W.biUnion fun e => ball (u e) 32

def guard (F G : Site n → Cell n) (a b : Cell n) (Z : Finset I)
    (loc : I → Cell n) (cost : I → ℕ) (u : E → Cell n) (W : Finset E) :=
  walls F G a b Z loc cost ∪ stain u W

omit [Fintype E] in
theorem spill (hs : Slope M) (hh : M.holes = holes M.loc Z loc cost)
    (hw : e ∈ M.blocked W) (he : dist e.1 c₀ ≤ 2) (G : Site n → Cell n) :
    M.loc c₀ ∈ guard M.loc G a b Z loc cost u W := by
  rcases (mem_filter.mp hw).2 with hr|hr
  · rw [hh] at hr
    exact mem_union_left _ (stop hr he _ _ _)
  apply mem_union_right
  refine mem_biUnion.mpr ⟨_,hr.1,inside.mpr ?_⟩
  rw [M.start]
  exact (hs.lip _ _).trans (by omega)

theorem near_end (h : c₀ ∈ Park.ends ({e} : Finset (Bond n))) : dist e.1 c₀ ≤ 1 := by
  obtain ⟨f,hf,he⟩ := Park.ends_mem.mp h
  rw [mem_singleton.mp hf] at he
  rcases he with rfl|rfl
  · exact (ends _).1
  exact (ends _).2

omit [Fintype E] in
theorem contains (hs : Slope M) (hh : M.holes = holes M.loc Z loc cost)
    (W : Finset E) (G : Site n → Cell n) :
    Contains M W (guard M.loc G a b Z loc cost u W) := by
  have hl (x) (hx : x ∈ Park.ends (M.blocked W)) :
      ∃ f ∈ M.blocked W, dist f.1 x ≤ 1 := by
    obtain ⟨f,hf,hx⟩ := Park.ends_mem.mp hx
    exact ⟨f,hf,near_end (Park.ends_mem.mpr ⟨_,mem_singleton_self _,hx⟩)⟩
  refine ⟨fun x hx => ?_,fun e he => ?_,fun ha => ?_,fun hb => ?_⟩
  · obtain ⟨f,hf,hx⟩ := hl x hx
    exact spill hs hh hf (by omega) G
  · obtain ⟨x,hx,h₁⟩ : ∃ x ∈ Park.ends (M.blocked W), dist e.1 x ≤ 1 := by
      rcases Park.incident_iff.mp he with h|h
      · exact ⟨_,h,(ends _).1⟩
      exact ⟨_,h,(ends _).2⟩
    obtain ⟨f,hf,h₂⟩ := hl _ hx
    rw [dist_symm] at h₁
    exact spill hs hh hf ((dist_tri f.1 x e.1).trans (Nat.add_le_add h₂ h₁)) G
  · rw [hh] at ha
    have he := protect (a := a) (b := b) ha hs.lip (by simp [M.left]) G
    rw [M.left] at he
    exact mem_union_left _ he
  rw [hh] at hb
  have he := protect (a := a) (b := b) hb hs.lip (by simp [M.right]) G
  rw [M.right] at he
  exact mem_union_left _ he

omit [Fintype E] in
theorem screen (hs : Slope M) (ht : Slope L) (hh : M.holes = holes M.loc Z loc cost)
    (hh' : L.holes = holes L.loc Z loc cost) (W : Finset E) :
    Screen M L W (guard M.loc L.loc a b Z loc cost u W) := by
  refine ⟨contains hs hh W L.loc,?_,fun e he => ?_⟩
  · have hc := contains ht hh' W M.loc
    rw [guard,walls_symm] at hc
    exact hc
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,he,inside.mpr (by simp)⟩)

end AH.Cubic
