module

public import Pairing.ExteriorHeader

/-! # A single row determines all its observed colours, also on an idle bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝒪" => overlay φ layer Z

def soloPins (A : B → Bin n) (δ : I → X) (T : Record X (side n))
    (x : X) (w : Word B I) (z : Slots A w) (b : B) (k a : ℕ) (p : Bool) :=
  k ∈ ({(A b).first,(A b).first+1} : Finset ℕ) ∧ a < (A b).len ∧
    (T ((A b).stage a)).map (fun q =>
      (q.1,decide (Wire.pin (location A δ x w z ((A b).stage a)) q.1 = 1))) =
        some (site δ (first A) x w k,p)

variable {z : Slots A word}

omit [Fintype X] [Fintype I] in
theorem solo_same (hc : sameClock T T') :
    soloPins A δ T x word z = soloPins A δ T' x word z := by
  funext b k a p
  cases he : T ((A b).stage a) with
  | none => simp [soloPins,he,(hc.empty _).mp he]
  | some q =>
    obtain ⟨y,q⟩ := q
    obtain ⟨p',hp'⟩ := (hc _ _).mp ⟨q,he⟩
    simp [soloPins,he,hp']

theorem solo_pins_eq (hh : ∀ b k a p,
      k ∈ ({(A b).first,(A b).first+1} : Finset ℕ) → a < (A b).len →
      T ((A b).stage a) = some (𝒲 k,p) →
      φ (π₀ ((A b).stage a),𝒲 k) = Wire.pin (location A δ x word z ((A b).stage a)) (𝒲 k)) :
    rowPins A δ (paint I T φ) x word = soloPins A δ T x word z := by
  funext b k a p
  apply propext
  apply and_congr_right
  intro hk
  apply and_congr_right
  intro ha
  cases ht : T ((A b).stage a) with
  | none => simp [paint,ht]
  | some q =>
    obtain ⟨u,q⟩ := q
    by_cases hu : u = 𝒲 k
    · subst u
      simp only [paint,ht,Option.map_some,hh b k a q hk ha ht]
    change u ≠ site δ (first A) x word k at hu
    simp [paint,ht,hu]

namespace VisibleBand
variable (h : VisibleBand δ T S A L φ τ α words layer Z)
include h

theorem solo_read (hi : i ∈ Z) {t₀ : Slots A (words i)}
    (hp : ∀ u y, Wire.zIndex n u ∈ S →
      layer i (π₀ u,y) = Wire.pin (location A δ (α i) (words i) t₀ u) y) :
    rowPins A δ (paint I T 𝒪) (α i) (words i) = soloPins A δ T (α i) (words i) t₀ := by
  apply solo_pins_eq
  intro b k a p hk ha ht
  exact (h.on_row hi hk ha ht).trans (hp _ _ (h.band.sub ha))

end VisibleBand

end AH.Census.Group.Heat.Motion.Passage
