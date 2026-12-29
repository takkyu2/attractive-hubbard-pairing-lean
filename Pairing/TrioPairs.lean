module

public import Pairing.TrioCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite list of possible charged exit pairs in a measurement interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "𝓣₇" => (projected e 𝓢₇ T)
local notation "𝓟₇" => F.reserved
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

theorem start (i : Fin p) : (F.cut i false).val = F.beginAt i + F.edge := by
  rw [F.moment]; simp [base,shift]

theorem finish (j : Fin p) :
    (F.cut j true).val+F.edge = F.beginAt j+F.period := by
  rw [F.moment]
  simp only [base,shift,period]
  ring

theorem lower (h : i ≤ j) (t : Bool) : F.cut i t ≤ F.cut j t := by
  rw [Fin.le_def,F.moment,F.moment]
  unfold base beginAt
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _) _

theorem across (h : i ≤ j) : ξ₇ < ζ₇ := by
  apply lt_of_le_of_lt (F.lower h false)
  rw [Fin.lt_def,F.start,F.moment]
  have := F.pos
  simp only [base,shift]
  omega

def candidates (i j : Fin p) : Finset (Slot p × Slot p) :=
  univ.filter fun z => z.1.2 = none ∧ z.2.2 = none ∧ i ≤ z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ j

omit [AddCommGroup X] [Fintype X] in
theorem includes (hs : ¬motionAt f c 𝓢₇ 𝓟₇ 𝓣₇)
    (hx : x ∈ moving f c 𝓓₇ 𝓣₇) (hy : y ∈ moving f c 𝓓₇ 𝓣₇)
    (ho : (F.bins x).stop ≤ (F.bins y).first)
    (hl : (ξ₇).val < (F.bins x).stop) (hr : (F.bins y).first ≤ (ζ₇).val) :
    (x,y) ∈ candidates i j := by
  have hm := F.move hs hx
  have hn := F.move hs hy
  rw [F.last,F.first] at ho
  rw [F.last,F.start] at hl
  rw [F.first] at hr
  refine mem_filter.mpr ⟨mem_univ _,hm,hn,?_,?_,?_⟩
  · exact le_of_not_gt fun he => hl.not_ge ((F.contained x).2.trans
      ((F.earlier he).trans (Nat.le_add_right ..)))
  · have ht := (F.length_bound x).1
    change 2*F.edge ≤ F.extent x.2 at ht
    have hp := F.pos
    by_contra! he
    have hv : F.beginAt y.1 ≤ F.beginAt x.1 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    unfold base at ho
    rw [hm,hn] at ho
    rw [hm] at ht
    omega
  · by_contra! he
    have he' := (F.earlier he).trans ((F.contained y).1.trans hr)
    have hf := F.finish j
    have := F.pos
    omega

end AH.Census.Group.Trio
