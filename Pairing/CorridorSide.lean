module

public import Pairing.CorridorClock
public import Pairing.GuardTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From an accepted flight in a prepared scan to a physical recording test -/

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

variable {x' y' : X} {w v : Word B I} {r s' : Trip X B C I}

variable [NeZero L] (g : Spectral.Grid δ L) {a R : ℝ} {G : Gauge} {b : B}

variable {z z' : X} {V : X → Prop} {T : Traffic B X} {y₀ : J → X} {q : J → Word B I}

variable {n : ℕ} {A : B → Bin n} {ι : Type} [Nonempty ι] {a₀ : Dial n X ι}

variable {e₀ : ι ↪ X} {F : ι → J'} {c₀ : J'} {S : Finset (Coord n)}
    {T₀ : Record X (side n)} {K L₀ h : ℕ} {t U β : ℝ}

open Table.Recorder
variable {G₀ : Finset (Strip X I (side n))}

omit [NeZero L] in
theorem accepted_side (hp : Prepared e₀ δ F c₀ S A T₀ K L₀ h t U β η)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₀ h)
    (hu : ∀ b, 0 ≤ u b) (hΘ : 0 < ∑ b, u b) (hx : inBox g (D*σ) (x-z))
    (hw : accepts A δ u T (scanDial e₀ S T₀ t β h) m σ D H η x w)
    (hF : ∀ y, inBox g (reachSize σ D H) (y-z) → face e₀ F c₀ y)
    (hG : ∀ y, inBox g (reachSize σ D H) (y-z) → encloses G₀ S y) :
    SideTest δ T₀ S A T G₀ L₀ t U β η (scanDial e₀ S T₀ t β h) x w :=
  ⟨rfl,hw.2.1,fun k => hG _ (solo_region g hw.1 hu hΘ hx le_rfl k).1,
    hg,J',F,c₀,K,hp,along g hw.1 hu hΘ hx le_rfl hF⟩

end Passage
end AH.Census.Group.Heat.Motion
