module

public import Pairing.Corridor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Certifying a clock corridor directly on a prepared physical record -/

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
local notation "Θ" => (∑ b, u b)

variable {z z' : X} {V : X → Prop} {T : Traffic B X} {y₀ : J → X} {q : J → Word B I}

variable {n : ℕ} {A : B → Bin n} {ι : Type} [Nonempty ι] {a₀ : Dial n X ι}

variable {e₀ : ι ↪ X} {F : ι → J'} {c₀ : J'} {S : Finset (Coord n)}
    {T₀ : Record X (side n)} {K L₀ h : ℕ} {t U β : ℝ}

omit [Fintype X] [NeZero L] in
theorem prepared_corridor
    (hd : Simple δ) (hp : Prepared e₀ δ F c₀ S A T₀ K L₀ h t U β η)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (he : 12*η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₀ h)
    (hτ : ∀ b, u b = duration (A b).indices (β*scale t U))
    (hu : ∀ b, 0 ≤ u b) (hΘ : 0 < Θ)
    (hF : ∀ y, inBox g (reachSize σ D H) (y-z) → face e₀ F c₀ y)
    (hc : T.reflects δ (first A) (fun x => inBox g (reachSize σ D H) (x-z)) y₀ q) :
    Corridor g A u T (scanDial e₀ S T₀ t β h) m σ D H η z y₀ q :=
  ⟨hc,fun _ hx _ hw => local_rates g hd hp ht hβ hU hη he hg hw hτ hu hΘ hx le_rfl hF⟩

end Passage
end AH.Census.Group.Heat.Motion
