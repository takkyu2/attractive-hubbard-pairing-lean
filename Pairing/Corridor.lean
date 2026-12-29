module

public import Pairing.TrafYield
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coverage around either physical endpoint by an observed family of background paths -/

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
local notation "𝔄" => solo G d u a R σ H D w

variable {z z' : X} {V : X → Prop} {T : Traffic B X} {y₀ : J → X} {q : J → Word B I}

variable {n : ℕ} {A : B → Bin n} {ι : Type} [Nonempty ι] {a₀ : Dial n X ι}
local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "d₁" => first A
local notation "P₆" => admit y₀ q δ Γ₇ d₁ u a₇ R₇ σ H D

def reachSize (σ D H : ℝ) := (D+H)*σ + D*σ + 1

structure Corridor (g : Spectral.Grid δ L) (A : B → Bin n) (u : B → ℝ)
    (T : Traffic B X) (a : Dial n X ι) (m : ℕ) (σ D H η : ℝ)
    (z : X) (y₀ : J → X) (q : J → Word B I) : Prop where
  covers : T.reflects δ (first A) (fun x => inBox g (reachSize σ D H) (x-z)) y₀ q
  clock : ∀ x, inBox g (D*σ) (x-z) → ∀ w, solo (regime I m σ) (first A) u
    ((runway I m σ)^2) ((m:ℝ)^2 * runway I m σ) σ H D w → Accurate a A δ u η x w

omit [Fintype X] [NeZero L]
omit [Fintype I] in
theorem still (h : 0 ≤ D) (x : X) : inBox g D (x-x) := by
  rw [sub_self]
  refine ⟨0,?_,fun _ => by simpa⟩
  simp [project]
  rfl

variable [Fintype J]
theorem Corridor.funds
    (hc : Corridor g A u T a₀ m σ D H η z y₀ q)
    (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ) (hx : inBox g (D*σ) (x-z))
    (hw : P₆ x y w) : cleared A δ u T a₀ m σ D H η x w := by
  obtain ⟨ha,hb⟩ := free_in g hw.1 hu ht hx (le_refl (reachSize σ D H)) hc.covers hw.2
  exact ⟨⟨hw.1,ha,hc.clock _ hx _ hw.1⟩,hb⟩

theorem Corridor.to_end
    (hc : Corridor g A u T a₀ m σ D H η y y₀ q)
    (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ) (hw : P₆ x y w) (hd : dest δ w = y-x) :
    cleared A δ u T a₀ m σ D H η x w := by
  have hh := solo.last g hw.1
  rw [hd] at hh
  exact hc.funds g hu ht (hh.flip g) hw

end Passage
end AH.Census.Group.Heat.Motion
