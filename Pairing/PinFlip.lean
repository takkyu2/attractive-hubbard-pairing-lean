module

public import Pairing.PinEntrance
public import Pairing.Toggle
public import Pairing.RelativeGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A mass preserving involution repairs the single exceptional pin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep
open GibbsTrace Wick Records Wire Wick.Clock Matrix Panel Wick.Clock.ArrayCore

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    (δ : I → X) (t U μ β : ℝ) (i : I) {N n : ℕ}
    {r : Stamp N (width X I)} {v : Fin N} {T : Record X N} {x y : X}
local notation "𝓣" => (pinSlot X I v)
local notation "𝓐" => (spacetime δ t U μ β i)

def openFlip (I : Type) [Fintype I] (v : Fin N) (y : X) : Equiv.Perm (Record X N) :=
  let W := fun z : Point X I N => z = (pinSlot X I v,y)
  ⟨toggle W,toggle W,toggle_twice W,toggle_twice W⟩

local notation "𝓕" => (openFlip I v y)
local notation "𝓦" => (fun z : Point X I N => z = (𝓣,y))

theorem openFlip_at (h : T v = some (y,false)) : 𝓕 T v ≠ some (y,false) := by
  change toggle 𝓦 T v ≠ _
  rw [toggle_at _ _ h]
  simp

theorem openFlip_mass (v : Fin N) (y : X) (T : Record X N) :
    Records.mass U β (openFlip I v y T) = Records.mass U β T :=
  ((toggle_clock (fun z : Point X I N => z = (pinSlot X I v,y)) T).mass_eq U β).symm

theorem openFlip_adj (x : X) :
    (𝓐 T).adjugate (𝓣,x) (𝓣,y) = (𝓐 (𝓕 T)).adjugate (𝓣,x) (𝓣,y) := by
  let χ : Point X I N → ℝ := fun z => if z = (𝓣,y) then 0 else 1
  have hh := toggle_local 𝓦 T (χ := χ) (fun z hz => ite_eq_left hz)
  have hg := toggle_clock 𝓦 T
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply]
  congr 1
  ext a b
  rw [Matrix.updateRow_apply,Matrix.updateRow_apply]
  by_cases he : a = (𝓣,y)
  · simp [he]
  simp only [ite_eq_right he]
  by_contra hn
  have hz := hh.affected hg δ t U μ β i a b hn
  simp [χ,he] at hz

theorem pin_either (x : X) (hr : r = 0 ∨ ∃ w, r = tick (width X I) w)
    (h : r.val+1 = (𝓣).val) (hy : firstSite δ ≠ y) (T : Record X N) :
    (𝓐 T).adjugate (𝓣,x) (𝓣,y) = (𝓐 T).adjugate (r,x) (r,y) ∨
    (𝓐 T).adjugate (𝓣,x) (𝓣,y) = (𝓐 (𝓕 T)).adjugate (r,x) (r,y) := by
  by_cases ht : T v = some (y,false)
  · exact .inr ((openFlip_adj δ t U μ β i x).trans
      (pin_entrance _ _ _ _ _ _ _ hr h hy (openFlip_at ht)))
  exact .inl (pin_entrance _ _ _ _ _ _ _ hr h hy ht)

end AH.Sweep
