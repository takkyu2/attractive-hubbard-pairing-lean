module

public import Pairing.NameTarget
public import Pairing.PulseSelectTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A total recording function preserving every supported timed route -/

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

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w
local notation "R₀" => Route X I A A'

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

structure Recorder (M : Table δ A A' ι Y J J') (T : Record X (side n))
    (S₁ S₂ : Finset (Coord n)) (t β : ℝ) where
  moves : ι → Pick Y → Route X I A A' → Finset (Block X I n)
  records : ∀ i l v, M.weight i l v ≠ 0 →
    written (M.a i l) (M.a' i l) A A' δ T S₁ S₂ t β (M.x i) v (moves i l v)

omit [Fintype ι] [Fintype Y] in
theorem recorder
    (hh : ∀ i l v, M.weight i l v ≠ 0 →
      housed (M.a i l) A δ T S₁ t β (M.x i) v.1.2.2.1 ∧
      housed (M.a' i l) A' δ T S₂ t β v.1.2.1 v.1.2.2.2) :
    Nonempty (Recorder M T S₁ S₂ t β) := by
  let g (i : ι) (l : Pick Y) (v : R₀) :=
    if h : M.weight i l v ≠ 0 then
      (M.write h (hh _ _ _ h).1 (hh _ _ _ h).2).exists.choose else ∅
  refine ⟨g,fun i l v h => ?_⟩
  simp only [g,dite_eq_left h]
  exact (M.write h (hh _ _ _ h).1 (hh _ _ _ h).2).exists.choose_spec

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

def parts (l : ι → Pick Y) (f : ι → Route X I A A') := fun i => g.moves i (l i) (f i)
def pool (l : ι → Pick Y) (f : ι → Route X I A A') (S : Finset ι) := S.biUnion (g.parts l f)

theorem chart (hr : M.tolls.short) (hw : singly w) (hf : 𝓓) (hs : Simple δ)
    (hd : Disjoint S₁ S₂) :
    Chart A A' δ M.x M.y M.mid ℓ f₀ (g.parts ℓ f₀) S := by
  have hm := fun i hi => g.records i _ _ (hf.1 i hi)
  have hy := fun i hi => M.supported (hf.1 i hi)
  exact ⟨fun i hi _ hq => (hm i hi).in_bin hq,
    fun i hi => (hm i hi).visible hs hd,
    fun i hi j hj hn => M.tolls.pair_on hr hw hf hi hj hn,
    fun i hi => (hy i hi).2.1,fun i hi => (hy i hi).2.2.1,fun i hi => (hy i hi).2.2.2⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
