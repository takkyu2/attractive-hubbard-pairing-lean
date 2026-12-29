module

public import Pairing.ListPlan
public import Pairing.RollTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A record of exactly the choices read by a local correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

structure Pick (Y : Type) where
  y : Y
  s : Option Bool

instance : Fintype (Pick Y) := Fintype.ofEquiv (Y × Option Bool)
  ⟨fun p => ⟨p.1,p.2⟩,fun p => (p.y,p.s),fun _ => rfl,fun _ => rfl⟩

def line (r : I ≃ Y) (w : I → Option Bool) (i : I) : Pick Y := ⟨r i,w i⟩

def snap (H : I → Prop) (l : I → A) (i : I) : Option A := if H i then some (l i) else none

def store (H : I → Prop) (F : (I → A) → ℝ) (k : I → Option A) :=
  if h : ∃ l, snap H l = k then max 0 (F h.choose) else 0

variable (H : I → Prop) (F : (I → A) → ℝ) (k : I → Option A)

omit [Fintype I] in
theorem store_nn : 0 ≤ store H F k := by
  unfold store
  split
  · exact le_max_left _ _
  exact le_rfl

omit [Fintype I] in
theorem stored (l : I → A) (h : 0 ≤ F l)
    (hl : ∀ l', (∀ i, H i → l' i = l i) → F l' = F l) :
    store H F (snap H l) = F l := by
  have he : ∃ l', snap H l' = snap H l := ⟨_,rfl⟩
  rw [store,dite_eq_left he,hl he.choose, max_eq_right h]
  intro i hi
  simpa only [snap,ite_eq_left hi,Option.some.injEq] using congrFun he.choose_spec i

def locked (H : I → Prop) (k : I → Option (Pick Y))
    (K : I → Y → Option Bool → ℝ) (i : I) (y : Y) (s : Option Bool) :=
  if (if H i then some (Pick.mk y s) else none) = k i then K i y s else 0

def free (H : I → Prop) (k : I → Option (Pick Y)) (G : I → C → Prop) (i : I) (c : C) :=
  (¬ H i ∧ k i = none) ∧ G i c

omit [Fintype Y] in
theorem raw_locked (k : I → Option (Pick Y)) (r : I ≃ Y) (w : I → Option Bool) :
    raw (locked H k K) w r = if snap H (line r w) = k then raw K w r else 0 := by
  by_cases he : snap H (line r w) = k
  · rw [ite_eq_left he]
    exact prod_congr rfl fun i _ => ite_eq_left (congrFun he i)
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end AH.Fibre
