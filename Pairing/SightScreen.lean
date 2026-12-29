module

public import Pairing.SightLevel
public import Pairing.PinEdit
public import Pairing.GateGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint tests and their independence of the pin occupations -/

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

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

def Lit (δ : I → X) (t β b : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A : Board X I n) (x : Label m X) :=
  ∀ y, signal δ t β b k d T A (x,y) ≤ 2

theorem Lit.of_pass {J : ℕ} [NeZero J] (f : Bond m X → Fin J)
    (h : ∀ y, signal δ t β b k d T A (x,y) ≤ Veil.Gate.tick (f (x,y))) :
    Lit δ t β b k d T A x :=
  fun y => (h y).trans (Veil.Gate.tick_range _).2.le

omit [Fintype I] [Fintype X] in
theorem sensor_of {f : Index X I → X} (hf : f = head δ ∨ f = tail δ) :
    ∃ v, sensor δ v = f := by
  rcases hf with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem Lit.pair (hd : Geometry d) (hb : 0 < b)
    (hL : Lit δ t β b k d T A x ∨ Lit δ t β b k d T A y)
    (f h : Index X I → X) (hf : f = head δ ∨ f = tail δ) (hh : h = head δ ∨ h = tail δ) :
    tension (edgeMeasure f t β k T y) (edgeMeasure h t β k T x)
      (A⁻¹.map abs) ≤ 8*expense t β b m * rate b (d x y) := by
  obtain ⟨v,rfl⟩ := sensor_of hf
  obtain ⟨w,rfl⟩ := sensor_of hh
  rcases hL with hx|hy
  · exact eye hb (hx y) (false,v,w)
  rw [hd.swap x y]
  exact eye hb (hy x) (true,v,w)

omit [AddCommGroup X] in
theorem same_edge (h : sameClock T T') (f : Index X I → X) (t β : ℝ) (k : ℕ)
    (x : Label m X) : edgeMeasure f t β k T x = edgeMeasure f t β k T' x := by
  funext u
  simp only [edgeMeasure,h.empty]

end AH.Sweep.Beacon
