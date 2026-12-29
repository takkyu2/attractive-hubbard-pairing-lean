module

public import Pairing.PathCap
import Mathlib.Tactic.Abel

/-! # A free translation action on the union over all integer copies -/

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

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

def sheet (m h : ℕ) (F R : Finset (Bond n)) (p : Field n) (A₀ : Field n → Prop)
    (u : Field n) := ∃ k, Leaf m h F R p A₀ k u

def lifted (H : Field n → Prop) (w : Stream n) := ∃ u, realFlow u = w ∧ H u
def indicator (H : Field n → Prop) (w : Stream n) := bit (lifted H w)

theorem indicator_at (H : Field n → Prop) (u : Field n) :
    indicator H (realFlow u) = bit (H u) := by
  rw [indicator,lifted]
  simp [realFlow_inj.eq_iff]

theorem lifted.shift (ha : lifted (sheet m h F R p A₀) w) (hv : Shift R p k v) :
    lifted (sheet m h F R p A₀) (w+realFlow v) := by
  obtain ⟨a,rfl,l,ha⟩ := ha
  exact ⟨_,real_add a v,_,ha.add hv⟩

theorem Shift.period (hv : Shift R p k v) :
    Period (indicator (sheet m h F R p A₀)) (realFlow v) := by
  intro x
  have he : lifted (sheet m h F R p A₀) (x+realFlow v) ↔ lifted (sheet m h F R p A₀) x := by
    refine ⟨fun hx => ?_,fun hx => hx.shift hv⟩
    have hh := hx.shift hv.neg
    rw [add_assoc,← real_add,add_neg_cancel,show realFlow (0 : Field n) = 0 by ext; simp [realFlow],
      add_zero] at hh
    exact hh
  rw [indicator,indicator,he]

theorem sheet_free (m h : ℕ) (F R : Finset (Bond n)) (p : Field n) (A₀ : Field n → Prop) :
    Free (realFlow p) (mask R) (indicator (sheet m h F R p A₀)) := by
  intro k f hf hb
  choose g hg using hf
  rw [show f = (fun x => (g x:ℝ)) from funext hg,← real_shift] at hb ⊢
  apply Shift.period (k := k)
  refine ⟨⟨g,rfl⟩,fun e he => ?_⟩
  have hz := hb (tail e) (mask_contains _ (ends_tail he)) e
    ⟨by simp,(unit e).trans (by decide)⟩
  rwa [realFlow,Int.cast_eq_zero] at hz

end AH.Park
