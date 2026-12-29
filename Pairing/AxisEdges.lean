module

public import Pairing.AxisFoliation
public import Pairing.LabelForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Degree and length of every planar stack edge -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray


variable {B : Type} [Fintype B] {n : ℕ}
    {d : B × QXY.Site n → B × QXY.Site n → ℕ}
local notation "𝒰" => (Stack.lift B (@Prod.fst (QXY.Site n) Bool))
local notation "𝒱" => (Stack.lift B (@QXY.tip n))

omit [Fintype B] in
theorem along_layer (hd : ∀ j x y, d (j,x) (j,y) = dist x y)
    (e : B × QXY.Bond n) : d (𝒰 e) (𝒱 e) ≤ 3 := by
  rw [Stack.lift,Stack.lift,hd,dist_symm]
  exact (dist_tip _).trans (by decide)

private theorem edge_eq {e : B × QXY.Bond n} {z : Bool} {x : B × QXY.Site n}
    (h : e ∈ univ.filter fun a => Label.endCell 𝒰 𝒱 a z = x) :
    Label.endCell 𝒰 𝒱 e z = x := (mem_filter.mp h).2

theorem layer_degree (z : Bool) (x : B × QXY.Site n) :
    (univ.filter fun a => Label.endCell 𝒰 𝒱 a z = x).card ≤ 7^4 := by
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  refine card_le_card_of_injOn (fun e => e.2.2) (fun _ _ => mem_univ _) ?_
  intro e he f hf h
  have hh := (edge_eq he).trans (edge_eq hf).symm
  refine Prod.ext ?_ (Prod.ext ?_ h)
  · cases z <;> exact congrArg (@Prod.fst B (QXY.Site n)) hh
  cases z
  · exact congrArg Prod.snd hh
  have ha : e.2.1 + QXY.step e.2.2 = f.2.1 + QXY.step f.2.2 := congrArg Prod.snd hh
  change e.2.2 = f.2.2 at h
  rw [h] at ha
  exact add_right_cancel ha

end AH.Mosaic.Atlas
