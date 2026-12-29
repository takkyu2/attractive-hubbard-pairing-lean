module

public import Pairing.RayFocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The random centers satisfy the simultaneous two-sided exposure test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

variable {A B : Cell n} {v : Bool → ℤ} {F : Cell n → Cell n}

def pos (v : Bool → ℤ) (o : Sample w) (t : ℕ) : Site n :=
  (t,line v o false t)

def center (F : Cell n → Cell n) (v : Bool → ℤ) (o : Sample w) (t : ℕ) :=
  F (pos v o t,line v o true t)

theorem Frame.inj (h : Frame A B w v F) : Injective F := by
  intro x y he
  exact separation.mp (by rw [← h.rigid,he,self])

theorem reach (x y : Coord n) : vertical 0 y ≤ vertical 0 x + vertical x y :=
  dist_tri (0,0) (x,0) (y,0)

theorem Frame.axial (h : Frame A B w v F) (o o' : Sample w) (t : ℕ) (ht : t ≤ w) :
    Axial w t (center F v o') (center F v o t) := by
  intro j hj
  have hn := h.size
  have h₁ := reach (j:Coord n) (t:Coord n)
  have h₂ := reach (t:Coord n) (j:Coord n)
  rw [straight (by omega),straight (by omega),
    show vertical (j:Coord n) t = vertical t j from dist_symm ..] at h₁
  rw [straight (by omega),straight (by omega)] at h₂
  rw [center,center,h.rigid,gap,pair_max]
  simp only [pos]
  omega

theorem Frame.film (h : Frame A B w v F) : Film (center (w := w) F v) := by
  refine ⟨h.axial,?_,?_⟩
  · intro i b s t g o x j _ hj
    simp only [center,pos,g.line_past o v _ x hj]
  intro i b s t g o j _ hj x x' he
  have hh := h.inj he
  funext d
  apply g.identify o v h.size hj d
  cases d
  · exact congrArg (fun p => p.1.2) hh
  exact congrArg Prod.snd hh

end AH.Cubic.RayPath
