module

public import Pairing.TripTicks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derive the calibration on both sites of every moving bin from a prepared band -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

variable {F : J → J'} {j₀ : J'} {S : Finset (Coord n)}
  {T : Record X (side n)} {K h : ℕ} {t U β : ℝ} {ι : J ↪ X}

def face (ι : J ↪ X) (F : J → J') (j₀ : J') (x : X) : Prop := ∃ j, ι j = x ∧ F j = j₀

def strand (ι : J ↪ X) (F : J → J') (j₀ : J') (A : B → Bin n)
    (δ : I → X) (x : X) (w : Word B I) : Prop :=
  ∀ l : Steps w, face ι F j₀ (beforeBin A δ x w l.val) ∧
    face ι F j₀ (beforeBin A δ x w l.val + direction δ (w l.val))

def scanDial (ι : J ↪ X) (S : Finset (Coord n)) (T : Record X (side n))
    (t β : ℝ) (h : ℕ) : Dial n X J :=
  ⟨T,ι,projected ι S T,t,β,h⟩

omit [Fintype X] [Fintype I] [Nonempty J']

theorem calibrated_word (hs : Simple δ) (hp : Prepared ι δ F j₀ S A T K L h t U β η)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (he : 12*η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hw : strand ι F j₀ A δ x w) :
    Accurate (scanDial ι S T t β h) A δ
      (fun b => duration (A b).indices (β*scale t U)) η x w := by
  intro l
  obtain ⟨⟨k,hk,hk'⟩,⟨j,hj,hj'⟩⟩ := hw l
  have hn : j ≠ k := by
    intro h
    have hy := hj.symm.trans ((congrArg ι h).trans hk)
    rcases ht' : w l.val with _|v
    · exact l.property ht'
    rw [ht'] at hy
    exact hs.distinct _ _ v hy
  have hi (r : J) : invFun ι (ι r) = r := leftInverse_invFun ι.injective r
  simp only [rate,scanDial]
  rw [← hj,← hk,hi,hi]
  exact hp.live_rates ht hβ hU hη (by linarith) hg _ hj' hk' hn

end Passage
end AH.Census.Group.Heat.Motion
