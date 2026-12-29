module

public import Pairing.ClipBase
import Mathlib.Tactic.Abel

/-! # Capacity persists across the full pinned height orbit of a bounded insertion -/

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

theorem Base.move (hv : Base m h F R v) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hp : ∀ e, (p e).natAbs ≤ 10) (hp₀ : ∀ e ∈ R, p e = 0)
    (hg : ∀ e ∈ R, grad n g e = 0) : works m h F (v+p+grad n g) := by
  obtain ⟨f,he,hf,hs⟩ := hv.extend hh hp hg
  have hw := hv.visible.whole hh (by omega)
  have ha (e) (hr : e ∈ R) : (v+p+grad n g) e = v e := by
    rw [Pi.add_apply,Pi.add_apply,hp₀ e hr,hg e hr,add_zero,add_zero]
  have hu : area h (restrict R v) ⊆ area h (v+p+grad n g) := by
    rw [← restrict_eq ha]
    exact restrict_area ..
  apply Whole.works (g := total m h F (restrict R v)+f-g)
  constructor
  · intro e h'
    rw [ha e (hv.frozen h')]
    have h₁ := hw.stuck _ h'
    rwa [restrict,ite_eq_left (hv.frozen h')] at h₁
  · intro z hz
    rw [Pi.sub_apply,Pi.add_apply,hw.support _ (fun h' => hz (hu h')),zero_add,he _ hz,sub_self]
  · intro e h'
    rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,hw.freeze _ h',hf e (mem_union_left _ h'),
      hg e (hv.frozen h'),add_zero,sub_self]
  intro e
  rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hv.control hh hm hp hp₀ hf hs e)
  abel

theorem Base.all (hv : Base m h F R v) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hg : ∀ e ∈ R, grad n g e = 0) : works m h F (v+grad n g) := by
  simpa only [add_zero] using hv.move (p := 0) hh hm (by simp) (by simp) hg

end AH.Park
