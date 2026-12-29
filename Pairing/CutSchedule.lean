module

public import Pairing.FieldEnds
public import Pairing.TerminalLimit

/-! # A deterministic schedule at which to cut the actual determinant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]

variable {θ : ℝ}


structure Cuts (X : Type) (n k : ℕ) where
  v : Fin k → Fin n
  w : Fin k → Fin n
  x : Fin k → X
  y : Fin k → X

variable {l : ℕ} {C : Fin m → Single X} {c : Cuts X m l}

def Cuts.holds (c : Cuts X m l) (C : Fin m → Single X) :=
  Fields C c.v c.x c.w c.y

def zeroCuts (X : Type) : Cuts X 0 0 :=
  ⟨noneAt _,noneAt _,noneAt _,noneAt _⟩

def pivotCuts (x y : X) : Cuts X 2 1 :=
  ⟨fun _ => 0,fun _ => 1,fun _ => x,fun _ => y⟩

theorem zero_holds (X : Type) [Fintype X] : (zeroCuts X).holds blank := blank_fields

theorem pivot_holds (x y : X) : (pivotCuts x y).holds (pivot x y) := pivot_fields ..

def splice (a b : ℕ) (x : Fin k → X) (c : Cuts X m l) (y : Fin k → X) :
    Cuts X (spanCount k m a b) (k+l) where
  v := stack (Fin.natAdd a ∘ (id : Fin k → Fin k))
    (stack (Fin.natAdd b ∘ c.v) (Fin.natAdd b ∘ (noneAt (Fin k))))
  w := (stack (Fin.natAdd a ∘ (noneAt (Fin k)))
    (stack (Fin.natAdd b ∘ c.w) (Fin.natAdd b ∘ (id : Fin k → Fin k))))
      ∘ Fin.cast (by omega : k+l = 0+(l+k))
  x := Fin.append x (Fin.append c.x (noneAt X))
  y := (Fin.append (noneAt X) (Fin.append c.y (y ∘ Fin.rev)))
      ∘ Fin.cast (by omega : k+l = 0+(l+k))

theorem splice_ok (a b : ℕ) (x : Fin k → X) (hc : c.holds C) (y : Fin k → X) :
    (splice a b x c y).holds (tupleFields a b x C y) := by
  unfold Cuts.holds at hc
  exact (((raised_fields x).pad a).stack
    ((hc.pad b).stack ((lowered_fields y).pad b))).equalize (by omega)

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

def cutMass (D : Cuts X n k) :=
  ∑ T : Record X n, Records.mass U β T *
    (force (spacetime δ t U μ β i T) (nodes I D.w D.y) (nodes I D.v D.x)).det^2

theorem cuts_value (hc : c.holds C) :
    cutMass δ t U μ β i c = (staged δ t U μ β i C).trace := by
  unfold Cuts.holds at hc
  exact cut_total δ t U μ β i hc.up hc.down hc.apart hc.create hc.destroy hc.otherwise

def aligned (θ : ℝ) (n : ℕ) (x : Fin k → X) (c : Cuts X m l) (y : Fin k → X) :=
  splice (long k m θ n) (short θ n) x c y

theorem cut_limit (h : θ ∈ Set.Icc (0:ℝ) (1/4)) (hc : c.holds C) (x y : Fin k → X) :
    Tendsto (fun n => cutMass δ t U μ β i (aligned θ n x c y)) atTop
      (𝓝 (Z δ t U μ β * Supply.marked δ t U μ β (2*θ*β) (ordered C) x y)) := by
  refine (terminal_limit δ t U μ β i x C y h).congr ?_
  intro n
  exact (cuts_value _ _ _ _ _ _ (splice_ok _ _ _ hc _)).symm

end AH.Sweep
