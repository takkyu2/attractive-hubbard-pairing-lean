module

public import Pairing.FlatPeel

/-! # Exact colour readout on every visit of a site on an unregistered path -/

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
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒟" => (fun j => Bin.first (A j))
local notation "𝕜" => ({Bin.first (A b),Bin.first (A b)+1} : Finset ℕ)
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝒪" => overlay φ layer Z
local notation "𝓖" => flags T A φ

def rowPins (A : B → Bin n) (δ : I → X) (T : Record X (side n))
    (x : X) (word : Word B I) (b : B) (k a : ℕ) (p : Bool) :=
  k ∈ ({(A b).first,(A b).first+1} : Finset ℕ) ∧ a < (A b).len ∧
    T ((A b).stage a) = some (site δ (first A) x word k,p)

namespace VisibleBand
variable (h : VisibleBand δ T S A L φ τ α words layer Z)
include h

theorem off_pins (ha : BinPath δ 𝒟 𝓖 x word) (hk : k ∈ 𝕜)
    (hl : a < (A b).len) : 𝒪 (π₀ ((A b).stage a),𝒲 k) = φ (π₀ ((A b).stage a),𝒲 k) := by
  refine h.off_row ?_ hl
  exact (h.peel b).visible ((ha b).active (site_pair hk))

theorem foreign_pins (ha : BinPath δ 𝒟 𝓖 x word) :
    rowPins A δ (paint I T 𝒪) x word = rowPins A δ (paint I T φ) x word := by
  funext b k a p
  apply propext
  apply and_congr_right
  intro hk
  apply and_congr_right
  intro hl
  cases ht : T ((A b).stage a) with
  | none => simp [paint,ht]
  | some q =>
    obtain ⟨u,q⟩ := q
    by_cases he : u = 𝒲 k
    · subst u
      simp only [paint,ht,Option.map_some,h.off_pins ha hk hl]
    change u ≠ site δ (first A) x word k at he
    simp [paint,ht,he]

end VisibleBand

end AH.Census.Group.Heat.Motion.Passage
