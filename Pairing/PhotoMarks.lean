module

public import Pairing.PhotoSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering static prices from an initial mark and a list of active bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}

local notation "ℱ" => film δ T T' A A'

local notation "𝓜" => Matched δ T T' M M' A A' L

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

variable {N : ℕ}

variable {ι : Type} {E η D₀ : ℝ} {R : ℕ}
    {r : B → ℝ} {f : B → X → ℝ} {w : ι → B → X} {i : ι} {Z : Finset ι}
local notation "c₀" => chem (Fintype.card I) t U ν
local notation "τ₀" => (β*scale t U)
local notation "κ₀" => binError (Fintype.card I) R K E η
local notation "f₀" => Field.cost δ ν r f w i Z

local notation "𝓔" => Setting δ F S D K L h R t U β ν η E D₀
variable {a a' ε ε' : ℝ}

local notation "Φ" => projected e S T
local notation "Φ₁" => projected e S T'

local notation "𝓗" => Metered e F c S D T K L h t U β η
local notation "𝓗₁" => Metered e F c S D T' K' L h t U β η
local notation "𝓑" => Prepared e δ F c S D T K' L h t U β η

def initial (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (f : B → X → ℝ) (w : ι → B → X) (Z : Finset ι) :=
  ∀ b j, F j = c → ∃ i p, (D b).marks (projected e S T) j i p ∧
    bit p = Field.load (f b) (fun i => w i b) Z (e j)

omit [Fintype X] [AddCommGroup X] in
theorem initial.reports (hd : initial e F c S D T f w Z) : reports e F c S D T f w Z := by
  intro b j hj
  obtain ⟨i,p,hp,he⟩ := hd b j hj
  refine ⟨p,he,?_⟩
  rintro ⟨a,ha⟩ l q hq
  exact (ha j hj _ _ hq).trans (ha j hj _ _ hp).symm

variable [Fintype B] {H : Finset B}

omit [Fintype X] [AddCommGroup X] in
theorem retime (p : 𝓗) (hd : Layout S D) (g : sameClock T T')
    (hh : H.card ≤ K') (hf : ∀ b, b ∉ H → stays F c (D b) Φ₁) : 𝓗₁ := by
  refine transfer p hd g ((card_le_card ?_).trans hh)
  intro b hb
  exact of_not_not fun he => (mem_filter.mp hb).2 (hf b he)

omit [Fintype X] [Fintype I] in
theorem Setting.baseline [Fintype J] (a : 𝓔) (p : 𝓑)
    (g : sameClock T T') (hh : H.card ≤ K) (hf : ∀ b, b ∉ H → stays F c (D b) Φ₁) :
    Metered e F c S D T' K L h t U β η :=
  retime (p.metered a.ht a.hU a.hβ a.hη (by linarith only [a.he]) a.hg)
    a.band.fill.1 g hh hf

theorem Setting.single [Fintype J] (a : 𝓔) {T₀ : Record X (side n)}
    (p : Prepared e δ F c S D T₀ K' L h t U β η) (g : sameClock T₀ T)
    (m : 𝓜) (hc : inspects e δ F c S T T')
    (hh : H.card ≤ K)
    (hf : ∀ b, b ∉ H → stays F c (D b) Φ ∧ stays F c (D b) Φ₁)
    (hi : i ∉ Z) (hx : ∀ b, Field.Interior e δ F c (w i b))
    (hr : ∀ b, r b = duration (D b).indices τ₀)
    (hs : initial e F c S D T f w Z) (hs' : initial e F c S D T' f w (insert i Z)) :
    Estimate δ T T' L ℱ S t U c₀ β f₀ (2*κ₀) := by
  have h₁ := a.baseline p g hh (fun b hb => (hf b hb).1)
  exact a.estimate m hc h₁ (retime h₁ a.band.fill.1 m.clock hh (fun b hb => (hf b hb).2))
    hi hx hr hs.reports hs'.reports

end Photo
end AH.Census.Group
