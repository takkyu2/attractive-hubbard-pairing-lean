module

public import Pairing.NameRoster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equal inputs determine the departures and final positions of the selected names -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "B₀" => beforeBin A δ x w

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "𝓑" => clear δ b₀ x y w u₁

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
local notation "𝕍₁" => (Finset.biUnion Z₀ parts')
local notation "𝕎" => Roster A δ α words parts Z₀
local notation "𝕎₁" => Roster A δ α' words' parts' Z₀
local notation "𝐛" => begins (A b) q₀

theorem Roster.agree (h : 𝕎) (h' : 𝕎₁) (hi : o ∈ Z₀) (he : 𝕍 = 𝕍₁)
    (hx : α o = α' o) : words o = words' o := by
  have ht := h.trace hi
  rw [he,hx] at ht
  exact ht.unique (h'.trace hi)

theorem Roster.piece (h : 𝕎) (h' : 𝕎₁) (hi : o ∈ Z₀) (he : 𝕍 = 𝕍₁)
    (hx : α o = α' o) (hb : 𝐛) (hq : q₀ ∈ parts o) : q₀ ∈ parts' o := by
  have hu : q₀ ∈ 𝕍₁ := he ▸ mem_biUnion.mpr ⟨_,hi,hq⟩
  apply (h'.owner hi hu hb).mpr
  dsimp only
  rw [← hx,← h.agree h' hi he hx]
  exact (h.reads o hi).source _ _ hq hb

omit [Fintype X] [Fintype I]

theorem final_position (d : B → ℕ) (hx : dest δ w = y-x) :
    site δ d x w (univ.sup d + 1) = y := by
  have ha : before d (univ.sup d + 1) = univ := by
    apply eq_univ_iff_forall.mpr
    intro b
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (le_sup (f := d) (mem_univ _))⟩
  rw [site,ha]
  change x + dest δ w = y
  rw [hx,add_sub_cancel]

theorem clear.finish (hc : clear δ d x y w u₁)
    (hx : dest δ w = e-x) (hy : dest δ u₁ = f-y) : e ≠ f := by
  rw [← final_position d hx,← final_position d hy]
  exact hc.1 _

theorem clear.fronts (hc : 𝓑) (b : B) : B₀ b ≠ beforeBin A δ y u₁ b := by
  rw [← as_bin,← as_bin]
  exact hc.1 _

end Passage
end AH.Census.Group.Heat.Motion
