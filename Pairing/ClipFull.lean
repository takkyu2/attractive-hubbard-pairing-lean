module

public import Pairing.DiffClip
public import Pairing.ParkAllow
import Mathlib.Tactic.Linarith

/-! # Pasting local repairs and restricting a global repair -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

def total (m h : ℕ) (F : Finset (Bond n)) (u : Field n) : Height n :=
  ∑ i ∈ roster h F u, fix (zone i) (taken i) m u

structure Whole (m h : ℕ) (F : Finset (Bond n)) (u : Field n) (f : Height n) : Prop where
  stuck : ∀ e ∈ F, u e = 0
  support : ∀ z ∉ area h u, f z = 0
  freeze : ∀ e ∈ F, grad n f e = 0
  bounded : ∀ e, |u e + grad n f e| ≤ (m:ℤ)

theorem works.whole (hw : works m h F u) (hh : 0 < h) (hm : h ≤ m) :
    Whole m h F u (total m h F u) := by
  refine ⟨hw.1,?_,?_,?_⟩
  · intro z hz
    rw [total,Finset.sum_apply]
    exact sum_eq_zero fun i hi => (piece_possible hw hi).chosen.border _
      (fun hin => hz ((roster_mem.mp hi).1.inside hin))
  · intro e he
    rw [total,map_sum,Finset.sum_apply]
    exact sum_eq_zero fun i hi => (piece_possible hw hi).chosen.outside _
      (fun ht => ((free_iff hi).mp ht).2 he)
  intro e
  rw [total,map_sum]
  exact updated_small hh hm hw e

def sectionOn (P : Finset (Site n)) (f : Height n) : Height n :=
  fun z => if z ∈ P then f z else 0

theorem grad_section {f : Height n} (hp : Island U P) (hz : ∀ z ∉ U, f z = 0)
    (he : e ∈ incident P) : grad n (sectionOn P f) e = grad n f e := by
  have ha : sectionOn P f (tail e) = f (tail e) := by
    by_cases ht : tail e ∈ P
    · exact ite_eq_left ht
    have hd := (incident_iff.mp he).resolve_left ht
    exact (ite_eq_right ht).trans (hz _ fun h =>
      ht ((hp.closed _ h _ (hp.inside hd) (unit _)).mpr hd)).symm
  have hb : sectionOn P f (head e) = f (head e) := by
    by_cases hd : head e ∈ P
    · exact ite_eq_left hd
    have ht := (incident_iff.mp he).resolve_right hd
    exact (ite_eq_right hd).trans (hz _ fun h =>
      hd ((hp.closed _ (hp.inside ht) _ h (unit _)).mp ht)).symm
  rw [grad_at,ha,hb,grad_at]

theorem Whole.works (hw : Whole m h F u g) : works m h F u := by
  refine ⟨hw.stuck,fun P hp => possible_iff.mpr ⟨sectionOn P g,?_⟩⟩
  have ha : ∀ z ∉ P, sectionOn P g z = 0 := fun _ hz => ite_eq_right hz
  refine ⟨ha,?_,?_⟩
  · intro e he
    by_cases hs : e ∈ incident P
    · rw [grad_section hp hw.support hs]
      exact hw.freeze e (Classical.byContradiction fun hn => he (mem_sdiff.mpr ⟨hs,hn⟩))
    exact border_zero ha hs
  intro e he
  rw [grad_section hp hw.support (mem_sdiff.mp he).1]
  exact hw.bounded _

theorem restrict_area (h : ℕ) (S : Finset (Bond n)) (u : Field n) :
    area h (restrict S u) ⊆ area h u := by
  refine patch_mono fun e => ?_
  rw [weight_restrict]
  split <;> omega

end AH.Park
