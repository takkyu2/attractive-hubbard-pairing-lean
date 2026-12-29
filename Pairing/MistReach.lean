module

public import Pairing.MistCloud
public import Pairing.PathCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform expected gain after the complete adaptive observation procedure -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

theorem Thin.down {Y : Ω → Finset (Site n)} (h : Thin μ β X) (hs : ∀ o, Y o ⊆ X o) :
    Thin μ β Y := by
  obtain ⟨E,k,hc,hj⟩ := h
  exact ⟨E,k,⟨hc.bound,fun o x hx => hc.covers o x (hs o hx)⟩,hj⟩

def required := reserveFor (reserveFor (reserveFor (reserveFor (reserveFor 1000))))

theorem Thin.all_masks (h : Thin μ required X) :
    Thin μ 1000 (fun o => Park.cloud 6 (Park.envelope (X o))) :=
  ((((h.cloud (m := 2) (by decide)).cloud (m := 2) (by decide)).cloud (m := 2)
    (by decide)).cloud (m := 5) (by decide)).cloud (m := 6) (by decide)

theorem read_gain {P : Stream n} {B : ℝ} (h : Thin μ required X)
    {F : Ω → Finset (Bond n)} {u : Ω → Park.Field n}
    (ha : ∀ o, Park.raw r (F o) (u o) ⊆ X o)
    (hr : 0 < r) (hw : ∀ o, Park.works m r (F o) (u o)) (T : Trial P B) :
    1/2 ≤ μ (fun o => prize T (Park.mask (Park.readSet m r (F o) (u o)))) := by
  apply Thin.gain (X := fun o => Park.mask (Park.readSet m r (F o) (u o))) _ T
  exact h.all_masks.down (fun o =>
    Park.cloud_mono ((Park.read_in (hw o) hr).trans (Park.envelope_mono (ha o))))

end AH.Risk
