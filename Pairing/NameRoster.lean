module

public import Pairing.NameBin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tracing a name forward through the unlabelled union of moves -/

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

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "B₀" => beforeBin A δ x w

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

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {pool base : Finset (Block X I n)} {q₀ : Block X I n}
  {parts' : ι → Finset (Block X I n)} {α' : ι → X} {words' : ι → Word B I}
  {track' : ι → Route X I A A'} {ℓ' : ι → Pick Ξ} {dir : Dir I}
local notation "𝕍" => (Finset.biUnion Z₀ parts)
local notation "𝐛" => begins (A b) q₀
local notation "𝐴" => (fun i => beforeBin A δ (α i) (words i))

def Transcript (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (V : Finset (Block X I n)) :=
  ∀ b d, w b = some d ↔ ∃ q ∈ V, begins (A b) q ∧
    q.lower.site = beforeBin A δ x w b ∧ sends δ q d

structure Roster (A : B → Bin n) (δ : I → X) (α : ι → X) (words : ι → Word B I)
    (parts : ι → Finset (Block X I n)) (Z : Finset ι) : Prop where
  reads : ∀ i ∈ Z, Visible A δ (α i) (words i) (parts i)
  apart : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ∀ b,
    beforeBin A δ (α i) (words i) b ≠ beforeBin A δ (α j) (words j) b

theorem Roster.owner (h : Roster A δ α words parts Z₀) (hi : o ∈ Z₀)
    (hq : q₀ ∈ 𝕍) (hb : 𝐛) : q₀ ∈ parts o ↔ q₀.lower.site = 𝐴 o b := by
  refine ⟨fun hh => (h.reads o hi).source b q₀ hh hb,fun he => ?_⟩
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hq
  have hj'' := (h.reads j hj).source b q₀ hj' hb
  have hn : j = o := of_not_not fun hn => h.apart _ hj _ hi hn _ (hj''.symm.trans he)
  rwa [← hn]

theorem Roster.trace (h : Roster A δ α words parts Z₀) (hi : o ∈ Z₀) :
    Transcript A δ (α o) (words o) 𝕍 := by
  intro b d
  have hg := h.reads o hi
  rw [hg.moves]
  exact ⟨fun ⟨q,hq,hb,he⟩ => ⟨q,mem_biUnion.mpr ⟨_,hi,hq⟩,hb,hg.source b q hq hb,he⟩,
    fun ⟨q,hq,hb,hs,he⟩ => ⟨q,(h.owner hi hq hb).mpr hs,hb,he⟩⟩

theorem Transcript.unique (h : Transcript A δ x w pool) (h' : Transcript A δ x u₁ pool) :
    w = u₁ := by
  have eq (k : ℕ) : ∀ b, (A b).first < k → w b = u₁ b := by
    induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb
      have hx : B₀ b = beforeBin A δ x u₁ b := by
        refine congrArg (x + ·) (sum_congr rfl fun j _ => ?_)
        by_cases hj : (A j).first < (A b).first
        · rw [ih j (by omega)]
        rw [ite_eq_right hj,ite_eq_right hj]
      have he (d : Dir I) : w b = some d ↔ u₁ b = some d := by rw [h b,h' b,hx]
      cases hw : w b with
      | some d => exact ((he d).mp hw).symm
      | none =>
        cases hv : u₁ b with
        | none => rfl
        | some d => exact hw.symm.trans ((he d).mpr hv)
  exact funext fun b => eq _ b (Nat.lt_succ_self _)

end Passage
end AH.Census.Group.Heat.Motion
