module

public import Pairing.VisitErase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Checks supplied by scans of the original configuration -/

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
local notation "α₁" => scanDial j S T t β h
local notation "Ω" => timing α₁ A δ x w

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "b₀" => (fun b => Bin.first (A b))

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}
local notation "𝓞" => overlay F₀ layer Z₀

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {Ω₀ : Type} {π : X → Ω₀} {ρ : Ω₀ → Ω₀ → ℕ} {o₀ : Ω₀}
  {r₀ r₁ r₂ r₃ K₀ : ℕ} {home : ι → Ω₀}

variable [Fintype ι] [Fintype J]
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {M M' : GibbsTrace.SqR (Node X I (side n))}
local notation "𝒃" => Viewing j δ T₀ F₀ S A π ρ home r₁ N K L R t U β ν η E x w

def Surveyed (j : J ↪ X) (δ : I → X) (T : Record X (side n))
    (S : Finset (Coord n)) (A : B → Bin n) (π : X → Ω₀) (ρ : Ω₀ → Ω₀ → ℕ) (home : ι → Ω₀)
    (r₁ N K L R : ℕ) (t U β ν η E : ℝ) (x : X) (w : Word B I) :=
  ∃ (G : Type) (F : J → G) (c : G) (o : Ω₀) (h r K' r₂ : ℕ) (D : ℝ),
    Photo.Setting δ F S A K L h R t U β ν η E D ∧
    Prepared j δ F c S A T K' L h t U β η ∧
    (∀ k, Field.Interior j δ F c (site δ (first A) x w k)) ∧
    (∀ k, F k = c → ρ o (π (j k)) ≤ r) ∧
    (univ.filter fun i => ρ o (home i) ≤ r+r₁).card ≤ r₂ ∧
    K'+r₂*N+r₂*N ≤ K

omit [Nonempty J] in
theorem Surveyed.view
    (ha : Surveyed j δ T₀ S A π ρ home r₁ N K L R t U β ν η E x w)
    (hm : Veil.Measure ρ) (hw : (∀ i ∈ Z₀, Watch T₀ A (layer i) δ (α i) (words i))) (hs : (∀ i ∈ Z₀, ∀ k, ρ (home i) (π (site δ b₀ (α i) (words i) k)) ≤ r₁)) (hn : (∀ i ∈ Z₀, jumps univ (words i) ≤ N)) (hφ : Pulse.pinned I T₀ 𝓞) : 𝒃 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hs₀,hb,hx,hp,hh,hk⟩ := ha
  exact view_after_erase hm hs₀ hb hw hs hn hp hφ hh hk hx

end Passage
end AH.Census.Group.Heat.Motion
