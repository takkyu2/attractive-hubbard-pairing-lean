module

public import Pairing.CubeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A boundary of linear size even on a finite torus -/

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

def shell (c : Site n) (r : ℕ) := univ.filter fun y => dist c y = r

@[simp] theorem shell_iff {y : Site n} : y ∈ shell c₀ r ↔ dist c₀ y = r := by simp [shell]

theorem shell_card (c : Site n) (r : ℕ) : (shell c r).card ≤ 4*(2*r+1) := by
  let T := Icc (-(r:ℤ)) (r:ℤ)
  let R : Finset ℤ := {(r:ℤ),-(r:ℤ)}
  have hs : shell c r ⊆ ((R ×ˢ T) ∪ (T ×ˢ R)).image (fun z => spot c z.1 z.2) := by
    intro x hx
    have he := shell_iff.mp hx
    obtain ⟨i,j,hi,hj,hx'⟩ := spot_surj he.le
    refine mem_image.mpr ⟨(i,j),?_,hx'⟩
    have ht := spot_dist c (le_max_left i.natAbs j.natAbs) (le_max_right i.natAbs j.natAbs)
    rw [hx',he] at ht
    simp only [mem_union,mem_product,R,T,mem_insert,mem_singleton,mem_Icc]
    omega
  have hr : R.card ≤ 2 := by unfold R; exact (card_insert_le ..).trans (by simp)
  have ht : T.card = 2*r+1 := by unfold T; rw [Int.card_Icc]; omega
  refine ((card_le_card hs).trans card_image_le).trans ((card_union_le ..).trans ?_)
  rw [card_product,card_product,ht]
  nlinarith

def strip (c : Site n) (l : ℕ) := (shell c (6*l)).biUnion (fun y => disk y 3)

theorem strip_card (c : Site n) (hl : 0 < l) : (strip c l).card ≤ 2548*l := by
  refine card_biUnion_le.trans ((sum_le_sum fun y _ => disk_card y 3).trans ?_)
  rw [sum_const,smul_eq_mul]
  have := shell_card c (6*l)
  omega

theorem strip_near {x : Site n} (h : x ∈ strip c₀ l) : dist c₀ x ≤ 6*l + 3 := by
  obtain ⟨y,hy,hx⟩ := mem_biUnion.mp h
  exact (dist_tri _ y _).trans (Nat.add_le_add (shell_iff.mp hy).le (mem_disk.mp hx))

theorem rim_shell (h : Detour.rim (disk c₀ r) e) :
    ∃ x ∈ shell c₀ r, dist x e.1 ≤ 1 := by
  have h₁ := dist_tri c₀ (tip e) e.1
  have h₂ := dist_tri c₀ e.1 (tip e)
  rw [dist_symm e.1 (tip e)] at h₂
  have hh := dist_tip e
  rw [Detour.rim,mem_disk,mem_disk] at h
  by_cases he : dist c₀ e.1 ≤ r
  · exact ⟨_,shell_iff.mpr (show dist c₀ e.1 = r by omega),by simp⟩
  exact ⟨_,shell_iff.mpr (show dist c₀ (tip e) = r by omega),hh⟩

theorem rim_strip (h : Detour.rim (disk c₀ (6*l)) e) {x : Site n} (hx : dist e.1 x ≤ 2) :
    x ∈ strip c₀ l := by
  obtain ⟨y,hy,he⟩ := rim_shell h
  exact mem_biUnion.mpr ⟨_,hy,mem_disk.mpr ((dist_tri y e.1 x).trans (Nat.add_le_add he hx))⟩

end AH.Cubic
