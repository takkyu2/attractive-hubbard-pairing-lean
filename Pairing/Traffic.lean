module

public import Pairing.SoloExtent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Occupations at cuts and exclusion sites for moving bins -/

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

structure Traffic (B X : Type) where
  here : ℕ → X → Bool
  wall : B → X → Prop

namespace Traffic
variable (T : Traffic B X)
def field (d : B → ℕ) (b : B) (x : X) := bit (T.here (d b) x)

def allowed (δ : I → X) (d : B → ℕ) (x : X) (w : Word B I) :=
  (∀ k, T.here k (site δ d x w k) = false) ∧
    ∀ b, w b ≠ none → ∀ k ∈ ({d b,d b+1} : Finset ℕ), ¬T.wall b (site δ d x w k)

def reflects (δ : I → X) (d : B → ℕ) (V : X → Prop) (z : J → X) (q : J → Word B I) :=
  (∀ k x, V x → T.here k x = true → ∃ j, site δ d (z j) (q j) k = x) ∧
    ∀ b x, V x → T.wall b x → (∃ j, q j b ≠ none) ∨ b ∈ edgeTimes d

omit [Fintype B] [Fintype X] [AddCommGroup X] in
theorem field_nn (d : B → ℕ) (b : B) (x : X) : 0 ≤ T.field d b x := by
  unfold field bit
  split <;> simp

variable {T} {V : X → Prop} {z : J → X} {q : J → Word B I} [Fintype J]
omit [Fintype X]
omit [Fintype I] in

theorem reflects.permitted (h : T.reflects δ d V z q)
    (hV : ∀ k, V (site δ d x w k)) (ha : safe z q δ d (paused q d) x w) :
    T.allowed δ d x w := by
  constructor
  · intro k
    by_contra! he
    obtain ⟨j,hj⟩ := h.1 k _ (hV k) (by simpa using he)
    exact (ha.1 j _ (before_mem d k)).1 hj.symm
  intro b hb k _ he
  exact hb (ha.2 b ((paused_iff q).mpr (h.2 _ _ (hV k) he)))

theorem reflects.vacant (h : T.reflects δ d V z q)
    (hV : ∀ k a, V (near δ (site δ d x w k) a)) (ha : safe z q δ d (paused q d) x w) :
    Field.bill δ u (T.field d) (trail δ d x w) = 0 := by
  apply Field.bill_zero
  intro b a
  have hh := hV (d b) a
  unfold field bit
  apply ite_eq_right
  intro he
  obtain ⟨j,hj⟩ := h.1 _ _ hh he
  have hn := (ha.1 j _ (before_mem d (d b))).2
  change ¬nextTo δ (site δ d x w (d b)) (site δ d (z j) (q j) (d b)) at hn
  rw [hj] at hn
  have hz := Field.bond_dir δ (site δ d x w (d b)) a
  rw [Field.bond,ite_eq_right hn] at hz
  exact zero_ne_one hz
end Traffic

end Passage
end AH.Census.Group.Heat.Motion
