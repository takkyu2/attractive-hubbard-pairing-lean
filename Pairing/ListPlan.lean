module

public import Pairing.QuotaFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite mixture of arbitrary one-body assignment problems on the same cell graph -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

structure Plan (u v : E → C) (p : Bool → C) (η : ℝ) (J : Type) where
  I : J → Type
  Y : J → Type
  rows : ∀ j, Fintype (I j)
  ends : ∀ j, Fintype (Y j)
  weight : J → ℝ
  nn : ∀ j, 0 ≤ weight j
  d : ∀ j, Y j → C
  K : ∀ j, I j → Y j → Option Bool → ℝ
  P : ∀ j, I j → Tag (Y j) E C → ℝ
  G : ∀ j, I j → C → Prop
  terms : ∀ j, Contract u v p (d j) (K j) (P j) (G j) η

attribute [instance] Plan.rows Plan.ends

namespace Plan

variable (L : Plan u v p η J)

abbrev ListAt (j : J) := L.I j → Tag (L.Y j) E C
abbrev Key := Σ j, L.ListAt j
abbrev In := Σ j, L.I j ≃ L.Y j
abbrev Out := Σ j, (L.I j ≃ L.Y j) × L.ListAt j × (L.I j → Bool)

def index (x : L.Out) : L.Key := ⟨x.1,x.2.2.1⟩
def before (x : L.Out) : L.In := ⟨x.1,x.2.1⟩
def current (x : L.Out) := flow x.2.2.1 x.2.2.2
def pinned (j : L.Key) := hasPins j.2
def roads (B : ℝ) (j : L.Key) := available u v j.2 B
def low (B : ℝ) (j : L.Key) := short j.2 B
def need (H : ℝ) (x : L.In) :=
  univ.filter fun c => supply (L.G x.1) (L.d x.1) (shut (L.I x.1)) x.2 c < H

def book : Book u v p L.Key where
  N j := volume j.2
  D j := demand u v p (L.d j.1) j.2
  fee j := L.weight j.1 * fee u v p (L.d j.1) (L.P j.1) j.2
  nn j := mul_nonneg (L.nn _) (fee_nn _ _ _ _ _ (L.terms j.1).pos _)

def closed (F : L.In → ℝ) :=
  ∑ j, L.weight j * ∑ r, raw (L.K j) (shut (L.I j)) r * F ⟨j,r⟩

def full (F : L.Out → ℝ) :=
  ∑ j, L.weight j * ∑ r, ∑ a, ∑ b,
    mass u v p (L.d j) (L.P j) (shut (L.I j)) r a b * F ⟨j,r,a,b⟩

def openSum (z : Bool) := ∑ j, L.weight j * broken (L.K j) z

def Samples (μ : Mean Ω) (x : Ω → L.Out) (Z : ℝ) :=
  ∀ F, Z * μ (fun o => F (x o)) = L.full F

end Plan
end AH.Label
