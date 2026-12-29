module

public import Pairing.PhotoStill
public import Pairing.FieldStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading an added path from the static exponents of a prepared time band -/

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

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}
local notation "𝒜" => display e I F c S D T L

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

local notation "D₁" => (Empty.elim : Empty → Bin n)
local notation "𝒬" => display e I F c S D₁ T L
local notation "𝒬₂" => display e I F c S D₁ T' L
local notation "𝒫" => film δ T T' 𝒬 𝒬₂

variable {N : ℕ}

variable {ι : Type} {E η D₀ : ℝ} {R : ℕ}
    {r : B → ℝ} {f : B → X → ℝ} {w : ι → B → X} {i : ι} {Z : Finset ι}
local notation "c₀" => chem (Fintype.card I) t U ν
local notation "τ₀" => (β*scale t U)
local notation "κ₀" => binError (Fintype.card I) R K E η
local notation "f₀" => Field.cost δ ν r f w i Z

def reports (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (f : B → X → ℝ) (w : ι → B → X) (Z : Finset ι) :=
  ∀ b j, F j = c → ∃ p, bit p = Field.load (f b) (fun i => w i b) Z (e j) ∧
    (stays F c (D b) (projected e S T) → constantPin (D b) (projected e S T) j p)

omit [Fintype X] [AddCommGroup X] in
theorem reports.bits (h : reports e F c S D T f w Z) :
    ∃ a, Field.samples e F c f w Z a ∧
      ∀ b, readsWhenStill F c (D b) (projected e S T) (a b) := by
  let a (b : B) (j : J) := if hj : F j = c then (h b j hj).choose else false
  refine ⟨a,?_,?_⟩
  · intro b j hj
    simp only [a,dite_eq_left hj]
    exact (h b j hj).choose_spec.1
  intro b hb j hj
  simp only [a,dite_eq_left hj]
  exact (h b j hj).choose_spec.2 hb

variable [Fintype B] [Fintype J]

structure Setting (δ : I → X) (F : J → C) (S : Finset (Coord n)) (D : B → Bin n)
    (K L h R : ℕ) (t U β ν η E D₀ : ℝ) : Prop where
  ht : 0 < t
  hU : 0 < U
  hβ : 0 < β
  hn : 0 ≤ ν
  hv : ν ≤ 1
  hη : 0 < η
  he : η ≤ 1/2
  hw : Group.width F R
  hd : Simple δ
  hf : Fine D₀ η (dilate t U)
  hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h
  band : Ribbon S D L
  hE : 0 ≤ E
  hS : duration S (β*scale t U) ≤ E
  hl : ∀ i, D₀ ≤ duration (D i).indices (β*scale t U)
  hc : ∀ i, (2:ℝ)^K * duration (D i).indices (β*scale t U) ≤ 2*E

local notation "𝓔" => Setting δ F S D K L h R t U β ν η E D₀

theorem Setting.sees (a : 𝓔) (b : Metered e F c S D T K L h t U β η)
    (hs : reports e F c S D T f w Z) :
    Field.seen e δ F c D ν τ₀ f w Z (2*mainCost δ t U c₀ β T 𝒜) κ₀ := by
  obtain ⟨u,hu,hb⟩ := hs.bits
  exact ⟨u,hu,b.binned_bound a.ht a.hU a.hβ a.hn a.hv a.hη a.hw a.hd a.hf a.hg
    a.band.fill a.band.straight a.hE a.hS a.hl a.hc u hb⟩

theorem Setting.rate (a : 𝓔) (b : Metered e F c S D T K L h t U β η)
    (b' : Metered e F c S D T' K L h t U β η)
    (hi : i ∉ Z) (hx : ∀ b, Field.Interior e δ F c (w i b))
    (hr : ∀ b, r b = duration (D b).indices τ₀)
    (hs : reports e F c S D T f w Z) (hs' : reports e F c S D T' f w (insert i Z)) :
    |(𝒫).value t U c₀ β - f₀| ≤ 2*κ₀ := by
  rw [value,silent (D := D),silent (D := D),two_mul κ₀]
  exact Field.step a.hd hi hx hr (a.sees b hs) (a.sees b' hs')

end Photo
end AH.Census.Group
