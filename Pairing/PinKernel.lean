module

public import Pairing.SparseRows
public import Pairing.GridProbe
import Mathlib.Tactic.Ring

/-! # Splitting every physical gate row into a pinned difference and a single link -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Sweep

variable {X : Type} {n : ℕ}

abbrev Pins (n : ℕ) (X : Type) := Fin (n+1) → Option (X × Bool)

def atPin (R : Pins n X) (i : Fin (n+1)) (x : X) (v : Bool) := R i = some (x,v)
def uncut (R : Pins n X) (i : Fin (n+1)) (x : X) := ∀ v, ¬atPin R i x v

def spike (u v : Grid n X) : ℝ := if u = v then 1 else 0

def backbone (R : Pins n X) : SqR (Grid n X) := Matrix.of fun p q =>
  if atPin R p.1 p.2 true then spike p q
  else if atPin R p.1 p.2 false then free n X p q - spike p q
  else free n X p q

variable {i : Fin (n+1)} {x : X} {R : Pins n X} (v : Grid n X)

theorem backbone_full (h : atPin R i x true) :
    backbone R (i,x) v = spike (i,x) v := by simp [backbone,h]

theorem backbone_empty (h : atPin R i x false) :
    backbone R (i,x) v = free n X (i,x) v - spike (i,x) v := by
  simp [backbone,atPin,show R i = some (x,false) from h]

theorem backbone_free (h : uncut R i x) :
    backbone R (i,x) v = free n X (i,x) v := by simp [backbone,h true,h false]

theorem free_next (k : Fin n) :
    free n X (k.castSucc,x) v = spike (k.castSucc,x) v - spike (k.succ,x) v := by
  rcases v with ⟨j,y⟩
  have hh : k.val + 1 = j.val ↔ k.succ = j := by
    rw [Fin.ext_iff,Fin.val_succ]
  by_cases he : x = y <;> simp [free_entry,diff,Matrix.one_apply,
    turn,step,spike,Fin.castSucc_ne_last,he,hh]

theorem free_between {k : Fin (n+1)} (h : i.val+1 = k.val) :
    free n X (i,x) v = spike (i,x) v - spike (k,x) v := by
  let j : Fin n := ⟨i.val,by omega⟩
  have h₁ : i = j.castSucc := Fin.ext rfl
  have h₂ : k = j.succ := Fin.ext h.symm
  rw [h₁,h₂,free_next]

variable [Fintype X] (P : Fin (n+1) → Row X)

theorem row_pin (p : X × Bool) (hp : P i = stop p) (hr : R i = some p) :
    sparse P (i,x) v = backbone R (i,x) v := by
  rcases p with ⟨z,u⟩
  cases u <;> by_cases he : z = x <;>
    simp [sparse,row,backbone,atPin,hp,hr,stop,Sweep.jump,he,spike,sub_eq_add_neg]
  split <;> simp

theorem row_link (hp : (P i).a = 1) (hr : R i = none) :
    sparse P (i,x) v = backbone R (i,x) v +
      if (P i).y = x then (P i).b * spike (i,(P i).x) v else 0 := by
  simp [sparse,row,backbone,atPin,hp,hr,spike,add_ite]

end AH.Wick.Clock
