module

public import Pairing.TrafBox
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All hops used by a comparison path are calibrated in the physical corridor -/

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
local notation "k₀" => ((D+H)*σ)

variable {z z' : X} {V : X → Prop} {T : Traffic B X} {y₀ : J → X} {q : J → Word B I}

variable {n : ℕ} {A : B → Bin n} [Nonempty J] {ι : J ↪ X} {F : J → J'} {c₀ : J'}
    {S : Finset (Coord n)} {T₀ : Record X (side n)} {K L₀ h : ℕ} {t U β R₀ : ℝ}

omit [Fintype X] [Fintype I] [NeZero L] [Nonempty J] in
theorem along (hw : solo G (first A) u a R σ H D w) (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ)
    (hx : inBox g R₀ (x-z)) (he : k₀ + R₀ + 1 ≤ Z)
    (hF : ∀ y, inBox g Z (y-z) → face ι F c₀ y) : strand ι F c₀ A δ x w := by
  intro l
  have hs := solo_region g hw hu ht hx he (first A l.val)
  rw [← as_bin]
  change face ι F c₀ (site δ (first A) x w (first A l.val)) ∧ _
  refine ⟨hF _ hs.1,?_⟩
  rcases hh : w l.val with _|v
  · exact (l.property hh).elim
  exact hF _ (hs.2 v)

omit [Fintype X] [Fintype I] [NeZero L] in
theorem local_rates (hd : Simple δ) (hp : Prepared ι δ F c₀ S A T₀ K L₀ h t U β η)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (he : 12*η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₀ h)
    (hw : solo G (first A) u a R σ H D w)
    (hτ : ∀ b, u b = duration (A b).indices (β*scale t U))
    (hu : ∀ b, 0 ≤ u b) (hΘ : 0 < Θ)
    (hx : inBox g R₀ (x-z)) (hr : k₀ + R₀ + 1 ≤ Z)
    (hF : ∀ y, inBox g Z (y-z) → face ι F c₀ y) :
    Accurate (scanDial ι S T₀ t β h) A δ u η x w := by
  have hcs := along g hw hu hΘ hx hr hF
  rw [funext hτ]
  exact calibrated_word hd hp ht hβ hU hη he hg hcs

end Passage
end AH.Census.Group.Heat.Motion
