module

public import Pairing.ReadYard
public import Pairing.TrafRate

/-! # A common physical readout of a row across different exteriors -/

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


variable {T : Record X (side n)}

def rowAt (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (p : Bool → X) (x : X) (q : Option Bool × X × Route X I A A') :=
  Traceable A A' δ T x q.2.1 p q.1 q.2.2 ∧ (q.1 = none → ∀ b, q.2.2.1.1 ≠ p b)

def manifestAt (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (p : Bool → X) (x : X) :=
  if h : ∃ q, rowAt A A' δ T p x q then some h.choose else none

theorem Traceable.readout (ht : Traceable A A' δ T x y p s v)
    (hs : Simple δ) (hp : Injective p) (ha : s = none → ∀ z, v.1.1 ≠ p z) :
    manifestAt A A' δ T p x = some (s,y,v) := by
  unfold manifestAt
  split
  · rename_i h
    obtain ⟨h₀,h₁,h₂⟩ := h.choose_spec.1.matching ht hs hp h.choose_spec.2 ha
    exact congrArg some (Prod.ext h₀ (Prod.ext h₁ h₂))
  rename_i h
  exact (h ⟨(s,y,v),ht,ha⟩).elim

variable {Ω : Type} {gr : Spectral.Grid δ L}
    (R : Rules gr A A' ι Y J J' Ω)

omit [Fintype X] in
theorem Rules.exempt (hv : (R.table m σ D H η).weight i l v ≠ 0)
    (hs : l.s = none) (z : Bool) : v.1.1 ≠ R.mid z := by
  intro he
  have hn := (R.paid hv).2.2.2 hs z
  rw [he,sub_self,miles_self] at hn
  omega

end Passage
end AH.Census.Group.Heat.Motion
