module

public import Pairing.ShadowLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A symmetric kernel test on the eight possible directed gate pairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

abbrev Board (X I : Type) [Fintype X] [Fintype I] (n : ℕ) :=
  Matrix (Point X I (side n)) (Point X I (side n)) ℝ

def sensor (δ : I → X) (u : Bool) := if u then head δ else tail δ

def beam (δ : I → X) (t β : ℝ) (k : ℕ) (T : Record X (side n)) (A : Board X I n)
    (r : Bond m X) (w : Bool × Bool × Bool) :=
  let x := if w.1 then r.2 else r.1
  let y := if w.1 then r.1 else r.2
  tension (edgeMeasure (sensor δ w.2.1) t β k T y)
    (edgeMeasure (sensor δ w.2.2) t β k T x) (A⁻¹.map abs)

def tone (δ : I → X) (t β : ℝ) (k : ℕ) (T : Record X (side n)) (A : Board X I n)
    (r : Bond m X) :=
  univ.sup' univ_nonempty (beam δ t β k T A r)

def signal (δ : I → X) (t β b : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A : Board X I n) (r : Bond m X) :=
  tone δ t β k T A r / (4 * (expense t β b m * rate b (d (Prod.fst r) (Prod.snd r))))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}
local notation "B₀" => beam δ t β k T A r
local notation "S₀" => tone δ t β k T A r
local notation "D₀" => (expense t β b m * rate b (d (Prod.fst r) (Prod.snd r)))

theorem beam_le (w : Bool × Bool × Bool) : B₀ w ≤ S₀ :=
  le_sup' (beam δ t β k T A r) (mem_univ _)

theorem tone_le {u : ℝ} (h : ∀ w, B₀ w ≤ u) : S₀ ≤ u := sup'_le _ _ fun w _ => h w

omit [Fintype I] [Fintype X] in
theorem sensor_cases (δ : I → X) (u : Bool) : sensor δ u = head δ ∨ sensor δ u = tail δ := by
  cases u <;> simp [sensor]

theorem expense_pos (t β : ℝ) (hb : 0 < b) (m : ℕ) : 0 < expense t β b m := by
  unfold expense
  positivity

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem reference (hb : 0 < b) : 0 < D₀ :=
  mul_pos (expense_pos _ _ hb _) (rate_pos hb _)

end AH.Sweep.Beacon
