module

public import Pairing.RayMetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Moving the origin and choosing a longest, positively oriented coordinate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

open QXY.Dipole
variable {r : ℕ} {x y z : QXY.Coord n} {p q : Site n} {A B : Cell n}

def point (n : ℕ) (i j k : ℤ) : Cell n := ((i,j),k)

structure Frame (A B : Cell n) (w : ℕ) (v : Bool → ℤ) (F : Cell n → Cell n) : Prop where
  size : 2*w ≤ QXY.side n
  tilt : ∀ d, (v d).natAbs ≤ w
  beginAt : F 0 = A
  endAt : F (point n w (v false) (v true)) = B
  rigid : ∀ x y, gap (F x) (F y) = gap x y

def Ready (A B : Cell n) := ∃ w v F, Frame A B w v F

theorem Ready.move (h : Ready A B) (G : Cell n → Cell n)
    (hg : ∀ x y, gap (G x) (G y) = gap x y) : Ready (G A) (G B) := by
  obtain ⟨w,v,F,h⟩ := h
  exact ⟨w,v,G ∘ F,h.size,h.tilt,congrArg G h.beginAt,congrArg G h.endAt,
    fun x y => (hg ..).trans (h.rigid x y)⟩

theorem Ready.translate (h : Ready A B) (z : Cell n) : Ready (z+A) (z+B) :=
  h.move (z+·) (by intros; simp only [gap,pair_max,Prod.fst_add,Prod.snd_add,slide])

def mirror (x : Cell n) : Cell n := ((-x.1.1,x.1.2),x.2)
def switch (x : Cell n) : Cell n := ((x.1.2,x.1.1),x.2)
def rotate (x : Cell n) : Cell n := ((x.1.2,x.2),x.1.1)

theorem axial_frame {i j k : ℤ} (hi : 2*i.natAbs ≤ QXY.side n)
    (hj : j.natAbs ≤ i.natAbs) (hk : k.natAbs ≤ i.natAbs) : Ready 0 (point n i j k) := by
  have hr : Ready 0 (point n i.natAbs j k) :=
    ⟨i.natAbs,(fun d => if d then k else j),id,hi,by rintro (_|_); exact hj; exact hk,
      rfl,rfl,fun _ _ => rfl⟩
  rcases le_total 0 i with h|h
  · rwa [show (i.natAbs:ℤ) = i by omega] at hr
  have he := hr.move mirror (by intros; simp only [gap,pair_max,mirror,reflect])
  rw [show mirror 0 = (0:Cell n) by simp [mirror],
      show mirror (point n i.natAbs j k) = point n i j k by
        simp only [mirror,point,← Int.cast_neg]; rw [show -(i.natAbs:ℤ) = i by omega]] at he
  exact he

theorem short (x : QXY.Coord n) : ∃ i : ℤ, 2*i.natAbs ≤ QXY.side n ∧ (i:QXY.Coord n) = x := by
  have hl := x.val_lt
  by_cases he : 2*x.val ≤ QXY.side n
  · exact ⟨x.val,by omega,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  refine ⟨(x.val:ℤ)-QXY.side n,by omega,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_self,sub_zero]

theorem orientation (X : Cell n) : Ready 0 X := by
  obtain ⟨i,hi,ei⟩ := short X.1.1
  obtain ⟨j,hj,ej⟩ := short X.1.2
  obtain ⟨k,hk,ek⟩ := short X.2
  rw [← show point n i j k = X from Prod.ext (Prod.ext ei ej) ek]
  by_cases h : max j.natAbs k.natAbs ≤ i.natAbs
  · exact axial_frame hi (by omega) (by omega)
  rcases le_total k.natAbs j.natAbs with h'|h'
  · have he := (axial_frame (j := i) (k := k) hj (by omega) h').move switch
      (by intros; simp only [gap,pair_max,switch,max_comm])
    exact he
  have he := (axial_frame (j := i) (k := j) hk (by omega) h').move rotate
    (by intros; simp only [gap,pair_max,rotate,max_comm,max_left_comm])
  exact he

theorem frames (A B : Cell n) : Ready A B := by
  simpa using (orientation (B-A)).translate A

end AH.Cubic.RayPath
