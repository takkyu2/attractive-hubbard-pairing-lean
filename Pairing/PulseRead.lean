module

public import Pairing.PulseWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both timed legs are recovered from the ordinary moves of the row -/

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

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

omit [Fintype X] [AddCommGroup X] [Fintype I] in
theorem union_one {α : Type} [DecidableEq α] {U V W Z : Finset α}
    (he : U ∪ V = W ∪ Z) (h₁ : Disjoint U Z) (h₂ : Disjoint W V) : U = W := by
  ext i
  have hh : i ∈ U ∨ i ∈ V ↔ i ∈ W ∨ i ∈ Z := by rw [← mem_union,he,mem_union]
  exact ⟨fun hi => (hh.mp (.inl hi)).resolve_right (disjoint_left.mp h₁ hi),
    fun hi => (hh.mpr (.inl hi)).resolve_right (disjoint_left.mp h₂ hi)⟩

theorem written.recover (h₁ : written a a' A A' δ T' S S' t β x v V)
    (h₂ : written a a' A A' δ T' S S' t β x v' V)
    (hd : Disjoint S S') (hs : Simple δ)
    (he : dest δ v.1.2.2.1 = v.1.1 - x) (he' : dest δ v'.1.2.2.1 = v'.1.1 - x)
    (hf : dest δ v.1.2.2.2 = y - v.1.2.1) (hf' : dest δ v'.1.2.2.2 = y - v'.1.2.1) :
    v = v' := by
  obtain ⟨U₁,U₂,a₁,a₂,h₃⟩ := h₁
  obtain ⟨V₁,V₂,b₁,b₂,h₄⟩ := h₂
  have hu := union_one (h₃.symm.trans h₄) (a₁.inside.disjoint b₂.inside hd)
    (b₁.inside.disjoint a₂.inside hd)
  have hv := union_one (show U₂ ∪ U₁ = V₂ ∪ V₁ by rw [union_comm,← h₃,h₄,union_comm])
    (a₂.inside.disjoint b₁.inside hd.symm) (b₂.inside.disjoint a₁.inside hd.symm)
  have hw := a₁.word b₁ hs hu
  have hw' := a₂.word b₂ hs hv
  rw [hw,he'] at he
  rw [hw',hf'] at hf
  have ht : v.1 = v'.1 := Prod.ext (by simpa using he.symm)
    (Prod.ext (by simpa using hf.symm) (Prod.ext hw hw'))
  rcases v with ⟨p,z⟩
  rcases v' with ⟨p',z'⟩
  change p = p' at ht
  subst p'
  exact congrArg (Sigma.mk p) (Prod.ext (a₁.recover b₁ hu.subset) (a₂.recover b₂ hv.subset))

theorem written.unique (h₁ : written a a' A A' δ T' S S' t β x v V)
    (h₂ : written a a' A A' δ T' S S' t β x v V') : V = V' := by
  obtain ⟨_,_,a₁,a₂,rfl⟩ := h₁
  obtain ⟨_,_,b₁,b₂,rfl⟩ := h₂
  rw [a₁.unique b₁,a₂.unique b₂]

end Passage
end AH.Census.Group.Heat.Motion
