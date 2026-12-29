module

public import Pairing.PhotoPanel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From one physical static exponent to two integrated path costs -/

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

local notation "D₁" => (Empty.elim : Empty → Bin n)
local notation "𝒬" => display e I F c S D₁ T L
local notation "𝒬₂" => display e I F c S D₁ T' L
local notation "𝒫" => film δ T T' 𝒬 𝒬₂

variable {N : ℕ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

variable {ι : Type} {E η D₀ : ℝ} {R : ℕ}
    {r : B → ℝ} {f : B → X → ℝ} {w : ι → B → X} {i : ι} {Z : Finset ι}
local notation "c₀" => chem (Fintype.card I) t U ν
local notation "τ₀" => (β*scale t U)
local notation "κ₀" => binError (Fintype.card I) R K E η
local notation "f₀" => Field.cost δ ν r f w i Z

local notation "𝓔" => Setting δ F S D K L h R t U β ν η E D₀
variable {a a' ε ε' : ℝ}

structure Estimate (δ : I → X) (T T' : Record X (side n)) (L : ℕ) (W : Film X n)
    (S : Finset (Coord n)) (t U μ β a ε : ℝ) : Prop where
  interval : straight S
  price : ∃ V, Crop δ T T' L W S V ∧ |V.value t U μ β - a| ≤ ε

theorem Setting.estimate [Fintype J] [Fintype B] (a : 𝓔)
    (m : 𝓜) (hc : inspects e δ F c S T T')
    (b : Metered e F c S D T K L h t U β η) (b' : Metered e F c S D T' K L h t U β η)
    (hi : i ∉ Z) (hx : ∀ b, Field.Interior e δ F c (w i b))
    (hr : ∀ b, r b = duration (D b).indices τ₀)
    (hs : reports e F c S D T f w Z) (hs' : reports e F c S D T' f w (insert i Z)) :
    Estimate δ T T' L ℱ S t U c₀ β f₀ (2*κ₀) :=
  ⟨of_ribbon a.band,𝒫,m.static_crop hc a.hd,
    a.rate b b' hi hx hr hs hs'⟩

theorem Matched.split (m : 𝓜) (ha : Estimate δ T T' L ℱ S t U μ β a ε)
    (hb : Estimate δ T T' L ℱ S' t U μ β a' ε')
    (hl : localized δ T T' (S ∪ S') P) (hp : P.card ≤ N) (hd : Disjoint S S')
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hg : 𝓖) :
    |2*mainCost δ t U μ β T' A' - 2*mainCost δ t U μ β T A - (a+a')| ≤
      cost N Y + ε + ε' := by
  obtain ⟨V,hv,h₁⟩ := ha.price
  obtain ⟨V',hv',h₂⟩ := hb.price
  have hh := Photo.compare m.limited hv hv' m.clock hl hp hd ha.interval hb.interval
    ht hU hβ hμ hg
  rw [value] at hh
  rw [abs_le] at hh h₁ h₂ ⊢
  constructor <;> linarith only [hh,h₁,h₂]

end Photo
end AH.Census.Group
