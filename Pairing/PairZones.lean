module

public import Pairing.TripContact
public import Pairing.GasPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hard exclusions in a pair of binned paths -/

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

def site (δ : I → X) (d : B → ℕ) (x : X) (w : Word B I) (k : ℕ) :=
  x + walked δ (before d k) w

def trail (δ : I → X) (d : B → ℕ) (x : X) (w : Word B I) (b : B) := site δ d x w (d b)

def clear (δ : I → X) (d : B → ℕ) (x y : X) (w v : Word B I) :=
  (∀ k, site δ d x w k ≠ site δ d y v k) ∧
    ∀ b, w b ≠ none → v b ≠ none → ∀ k ∈ ({d b,d b+1} : Finset ℕ),
      ∀ l ∈ ({d b,d b+1} : Finset ℕ), site δ d x w k ≠ site δ d y v l ∧
        ¬nextTo δ (site δ d x w k) (site δ d y v l)

def apart (δ : I → X) (d : B → ℕ) (x y : X) (w v : Word B I) :=
  ∀ k l, site δ d x w k ≠ site δ d y v l ∧ ¬nextTo δ (site δ d x w k) (site δ d y v l)

omit [Fintype X] [Fintype I]

theorem as_bin {n : ℕ} (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I) :
    trail δ (fun b => (A b).first) x w = beforeBin A δ x w := by
  funext b
  simp only [trail,site,walked,before,sum_filter,beforeBin]

theorem clear.flip (hc : clear δ d x y w v) : clear δ d y x v w := by
  refine ⟨fun k => (hc.1 k).symm,fun b hb hb' k hk l hl => ?_⟩
  obtain ⟨hn,he⟩ := hc.2 b hb' hb l hl k hk
  refine ⟨hn.symm,?_⟩
  rintro ⟨a,ha,hb''⟩
  exact he ⟨rev a,by rw [src_rev,hb''],by rw [dst_rev,ha]⟩

theorem apart.free (h : apart δ d x y w v) (u : B → ℝ) :
    clear δ d x y w v ∧ Field.dues δ u (trail δ d x w) (trail δ d y v) = 0 :=
  ⟨⟨fun k => (h k k).1,fun _ _ _ k _ l _ => h k l⟩,Field.dues_zero fun b => (h (d b) (d b)).2⟩

variable [Fintype J] {z : J → X} {q : J → Word B I}

theorem free_of_safe (h : safe z q δ d (paused q d) x w) (j : J) (u : B → ℝ) :
    clear δ d x (z j) w (q j) ∧ Field.dues δ u (trail δ d x w) (trail δ d (z j) (q j)) = 0 := by
  refine ⟨⟨fun k => (h.1 j _ (before_mem d k)).1,?_⟩,
    Field.dues_zero fun b => (h.1 j _ (before_mem d (d b))).2⟩
  intro b hb hb'
  exact (hb (h.2 b ((paused_iff q).mpr (.inl ⟨j,hb'⟩)))).elim

end Passage
end AH.Census.Group.Heat.Motion
