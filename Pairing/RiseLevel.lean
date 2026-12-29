module

public import Pairing.ParkFix
import Mathlib.Tactic.Linarith

/-! # Level crossings on a finite family of edges control oscillation without simple paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

def levels (i j : ℤ) := Finset.Ico (min i j) (max i j)

theorem levels_count (i j : ℤ) : (levels i j).card = (i-j).natAbs := by
  rw [levels,Int.card_Ico]
  omega

theorem levels_skip {k : ℤ} :
    k ∉ levels i j ↔ (i ≤ k ↔ j ≤ k) := by
  rw [levels,mem_Ico]
  omega

def through (S : Finset (Bond n)) (x y : Site n) :=
  ∀ P : Site n → Prop, (∀ e ∈ S, P (tail e) ↔ P (head e)) → (P x ↔ P y)

theorem through.osc (h : through S x y) (g : Height n) :
    (g x-g y).natAbs ≤ ∑ e ∈ S, (grad n g e).natAbs := by
  have hs : levels (g x) (g y) ⊆ S.biUnion (fun e => levels (g (tail e)) (g (head e))) := by
    intro k hk
    by_contra hn
    have hp := h (fun z => g z ≤ k) (fun e he => levels_skip.mp fun he' =>
      hn (mem_biUnion.mpr ⟨e,he,he'⟩))
    exact levels_skip.mpr hp hk
  rw [← levels_count]
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simp only [grad_at,levels_count,le_refl]

def projectLine (d : Bool) (z y : Site n) : Site n :=
  if d then (y.1,z.2) else (z.1,y.2)

theorem project_dist (d : Bool) (hz : dist c z ≤ r) (hy : dist c y ≤ r) :
    dist c (projectLine d z y) ≤ r := by
  obtain ⟨i,j,hi,hj,rfl⟩ := spot_surj hz
  obtain ⟨a,b,ha,hb,rfl⟩ := spot_surj hy
  cases d
  · exact spot_dist c hi hb
  exact spot_dist c ha hj

theorem project_edge (d : Bool) (z : Site n) (e : Bond n) :
    projectLine d z (tail e) = projectLine d z (head e) ∨
    (tail (projectLine d z e.1,d) = projectLine d z (tail e) ∧
     head (projectLine d z e.1,d) = projectLine d z (head e) ∧
     coord d (tail (projectLine d z e.1,d)) = coord d z) := by
  rcases e with ⟨x,b⟩
  cases d <;> cases b <;> simp [projectLine,step,coord]

def lines (c : Site n) (r : ℕ) (z : Site n) :=
  (fromSet (disk c r)).filter fun e => coord e.2 (tail e) = coord e.2 z

theorem line_through (hz : dist c z ≤ r) (hy : dist c y ≤ r) (d : Bool) :
    through (lines c r z) z (projectLine d z y) := by
  intro P hp
  have hh : ∀ e, inner c r e → (P (projectLine d z (tail e)) ↔ P (projectLine d z (head e))) := by
    intro e he
    rcases project_edge d z e with h|⟨ht,hh,hc⟩
    · rw [h]
    have hu : (projectLine d z e.1,d) ∈ lines c r z :=
      mem_filter.mpr ⟨from_iff.mpr (mem_disk.mpr ((congrArg (dist c) ht).trans_le
        (project_dist d hz he.1))),hc⟩
    rw [← ht,← hh]
    exact hp _ hu
  have hc (a : Site n) (ha : dist c a ≤ r) :
      P (projectLine d z c) ↔ P (projectLine d z a) :=
    propagate (fun b => P (projectLine d z c) ↔ P (projectLine d z b)) Iff.rfl
      (fun e he => iff_congr Iff.rfl (hh e he)) ha
  simpa only [show projectLine d z z = z by cases d <;> rfl] using
    (hc z hz).symm.trans (hc y hy)

end AH.Park
