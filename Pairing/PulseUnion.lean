module

public import Pairing.PulseFamily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembling a background and the physical moves of any partial placement -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T



variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r
local notation "𝓡₂" => ordinary A' r'
local notation "q₁" => Beacon.quoteCost δ t U μ β T A r
local notation "q₂" => Beacon.quoteCost δ t U μ β T' A' r'

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}
local notation "𝓜" => Photo.Matched δ T T' Λ Λ₂ A A' L
local notation "ℱ" => Photo.film δ T T' A A'
local notation "a₁" => Photo.Estimate δ T T' L ℱ S t U μ β F₁ E₁
local notation "a₂" => Photo.Estimate δ T T' L ℱ S' t U μ β F₂ E₂

def joinMoves (base : Finset (Block X I n)) (parts : ι → Finset (Block X I n))
    (Z : Finset ι) := base ∪ Z.biUnion parts

def separate (base : Finset (Block X I n)) (parts : ι → Finset (Block X I n))
    (Z : Finset ι) :=
  (∀ i ∈ Z, Disjoint base (parts i)) ∧
  ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (parts i) (parts j)

omit [AddCommGroup X] in
theorem one_more (hi : o ∉ Z) (hf : separate base parts (insert o Z))
    (ha : 𝓡 = joinMoves base parts Z) (hb : 𝓡₂ = joinMoves base parts (insert o Z)) :
    adds A r A' r' (parts o) := by
  unfold adds
  rw [ha,hb,joinMoves,joinMoves,biUnion_insert,union_comm (parts o),← union_assoc]
  refine ⟨rfl,disjoint_union_left.mpr ⟨hf.1 _ (mem_insert_self ..),?_⟩⟩
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hz
  have hn : j ≠ o := fun he => hi (he ▸ hj)
  exact disjoint_left.mp (hf.2 _ (mem_insert_of_mem hj) _ (mem_insert_self ..) hn) hj' hz'

theorem quoted [Fintype κ] [Fintype κ'] [LinearOrder σ] [LinearOrder τ]
    (m : 𝓜) (ha : a₁) (hb : a₂) (hl : Photo.localized δ T T' (S ∪ S') P)
    (hp : P.card ≤ N) (hd : Disjoint S S')
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hg : 𝓖)
    (hV : adds A r A' r' V) (hprod : Product Λ V q)
    (hw : |l₂ - l₁ - 2*(q₂-q₁)| ≤ E) :
    |l₂ - l₁ - (Real.log q + F₁ + F₂)| ≤ E + Photo.cost N Y + E₁ + E₂ := by
  rw [increment m.clock m.left m.right hV hprod] at hw
  have hs := m.split ha hb hl hp hd ht hU hβ hμ hg
  rw [abs_le] at hw hs ⊢
  constructor <;> linarith only [hw,hs]

end Pulse
end AH.Census.Group
