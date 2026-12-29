module

public import Pairing.LensProof
public import Pairing.ExamReplay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use the alternative completion witnessing an adaptive read of a kernel test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Lens
variable {Y₀ : Type} [Fintype C] [Fintype Y₀]
    {g : Y₀ → Y₀ → ℕ} {loc : Y₀ → C} {Z : Finset Y₀}
    {b N M K : ℕ} {r : Y₀ × Y₀} {u : Y₀}

open Sweep.Beacon
variable {m : ℕ} [NeZero m] {v : Ω → Y₀ × Y₀ → ℝ}
    {L : Ω → Finset (Y₀ × Y₀)} {x : C} {o : Ω} {f : Y₀ × Y₀ → Fin m}

variable {I A Ω' R : Type} {H : Roll.Exam I A Ω' R}
  {z : Ω'} {e : R} {i : I} {origin : I → C} {value : Ω' → ℝ}

theorem exposure (hd : Measure d) (hg : Geometry g)
    (hr : r.1 ∈ Z) (hx : d (origin i) x ≤ M) (hK : 1 ≤ K)
    (hk : d (loc r.1) (origin i) + M < k)
    (hs : H.success z) (hi : H.suspect z e i) (hv : value z = v o r)
    (ht : H.test e z → ∀ w, H.allowed w → ¬ H.test e w →
      flip (Gate.tick (f r)) (value z) (value w))
    (hc : ∀ w, H.allowed w → (∀ j, H.rank e j < H.rank e i → H.view z j = H.view w j) →
      |value z-value w| ≤ 1/2 ∧
      (K * (span g r+1) < d (loc r.1) (origin i) →
        |value z-value w| ≤ q^(d (loc r.1) (origin i)+M+1))) :
    x ∈ impact d g loc Z (K+M) k q v (o,f) := by
  obtain ⟨w,hw,he,hh⟩ := hi
  have ha := ht (hs e) w hw he
  have hb := hc w hw hh
  rw [hv] at ha hb
  exact affected hd hg hr hx hK hk ha hb.1 hb.2

end Lens
end AH.Veil
