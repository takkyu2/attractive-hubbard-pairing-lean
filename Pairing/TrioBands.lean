module

public import Pairing.TrioTiming
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The entire measured set of labels fits in the coarse time strips of the scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

variable {a m N M K A h k' : ℕ} {b' H η ν β μ t' U D₀ R : ℝ}
    {i₀ j₀ : Fin p} {δ : I → X}
local notation "𝗓₈" => (F.offset+p*F.period-1)

theorem span_inside (hs : F.sheltered i j L a k N) :
    F.offset ≤ (ξ₇).val ∧ (ζ₇).val+2*N ≤ 𝗓₈ := by
  obtain ⟨u,v,⟨x,y,_,hv⟩,_,he⟩ := hs
  rw [F.first] at hv
  have hh := (F.contained y).2.trans (F.limit _)
  have hp := (F.length_bound y).1
  change 2*F.edge ≤ F.extent y.2 at hp
  have hpos := F.pos
  rw [F.start]
  exact ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),by omega⟩

def strips (k : ℕ) := 𝗓₈/k+1-F.offset/k

theorem bands (hs : F.sheltered i j L a k N) :
    ((ζ₇).val+2*N)/k-(ξ₇).val/k ≤ F.strips k := by
  have hh := F.span_inside hs
  exact tsub_le_tsub ((Nat.div_le_div_right hh.2).trans (Nat.le_succ _))
    (Nat.div_le_div_right hh.1)

theorem crosses {z : ↥(candidates i j)} :
    z.val.1.2 = none ∧ z.val.2.2 = none ∧
    i ≤ z.val.1.1 ∧ z.val.1.1 < z.val.2.1 ∧ z.val.2.1 ≤ j :=
  (mem_filter.mp z.property).2

theorem adjacent (z : ↥(candidates i j)) :
    (F.bins (z.val.1.1,some false)).stop = (F.bins z.val.1).first ∧
    (F.bins z.val.2).stop = (F.bins (z.val.2.1,some true)).first := by
  have he := crosses (z := z)
  have h₁ : z.val.1 = (z.val.1.1,none) := Prod.ext rfl he.1
  have h₂ : z.val.2 = (z.val.2.1,none) := Prod.ext rfl he.2.1
  exact ⟨(F.matched _).1.trans (congrArg (fun i => (F.bins i).first) h₁.symm),
    (congrArg (fun i => (F.bins i).stop) h₂).trans (F.matched _).2⟩

end AH.Census.Group.Trio
