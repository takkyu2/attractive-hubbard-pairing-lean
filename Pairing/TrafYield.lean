module

public import Pairing.TrafRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A pair of safe legs contributes all of its free mass, including the clock sum -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L}

def cleared (A : B → Bin n) (δ : I → X) (u : B → ℝ) (T : Traffic B X) (a : Dial n X J)
    (m : ℕ) (σ D H η : ℝ) (x : X) (w : Word B I) :=
  accepts A δ u T a m σ D H η x w ∧ Field.bill δ u (T.field (first A))
    (trail δ (first A) x w) = 0

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "D₀" => Table.base M₀ i l
local notation "K₀" => R.pass m σ D H η i l

variable {t : Trip X B C I} {A₁ : X → X → Word B I → Prop} {A₂ : X → X → Word C I → Prop}
local notation "h₀" => valid δ A₁ A₂ (R.x i) (R.y l.y) R.mid l.s
local notation "p₀" => pay δ R.u R.u' A₁ A₂ (R.x i) (R.y l.y) R.mid l.s

def passes (i : ι) (l : Pick Y) (m : ℕ) (σ D H η : ℝ) (t : Trip X B C I) :=
  cleared A δ R.u R.early (R.a i l) m σ D H η (R.x i) t.2.2.1 ∧
  cleared A' δ R.u' R.late (R.a' i l) m σ D H η t.2.1 t.2.2.2 ∧
  (l.s = none → ∀ b, gapRadius I m σ < mileage g (t.1 - R.mid b))

omit [Fintype X] in
theorem earn (hη : 0 < η) (he : 12*η ≤ 1) (hp : R.board.permit i l)
    (hq : h₀ t → R.passes i l m σ D H η t) : p₀ t ≤ subtotal D₀ t := by
  apply verify_charge R.time R.time' (M₀).phys.bounded hη he
  · intro h
    exact ⟨h.1,⟨trivial,h.2.1.2⟩,trivial,h.2.2.2⟩
  · intro h
    exact ⟨(hq h).1.1.2.2,(hq h).2.1.1.2.2⟩
  intro h z _
  obtain ⟨⟨hl,h₁⟩,⟨hr,h₂⟩,hm⟩ := hq h
  have hk : K₀ ⟨t,z⟩ := ⟨hp,hl,hr,hm⟩
  change rebate A A' δ R.u R.u' (R.early.field (first A))
    (R.late.field (first A')) (R.x i) (R.pass m σ D H η i l) ⟨t,z⟩ = 1
  rw [rebate,ite_eq_left hk,background,front,rear,h₁,h₂,add_zero,neg_zero,Real.exp_zero]

end Rules
end Passage
end AH.Census.Group.Heat.Motion
