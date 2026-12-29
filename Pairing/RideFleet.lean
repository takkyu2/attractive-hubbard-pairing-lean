module

public import Pairing.RideDisjoint
public import Pairing.RideHalves

/-! # An encoded family with all physical tiles, jumps, and seed witnesses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}

structure Fleet (δ : I → X) (W : Finset X) [Nonempty ↥W] (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (K L h : ℕ)
    (a₁ v a₂ : Fin (side n)) (Y₁ Y : Finset X) (q₀ : ι → X) where
  scan : (Scan (Parcel.home W) δ (fun _ => ()) () S D T K L h)
  ribbon : Ribbon S D L
  middle : (pinSlot X I a₁) < (pinSlot X I v) ∧ (pinSlot X I v) ≤ (pinSlot X I a₂)
  pins : ∀ τ x, (pinSlot X I a₁) < τ → τ ≤ (pinSlot X I a₂) → x ∈ Y →
    (τ,x) ∈ Set.range (position (lines δ 0 0 0 0 T) (display (Parcel.home W) I (fun _ => ()) () S D T L))
  seed : ι → (Deck (Parcel.home W) I (fun _ => ()) () S D T L)
  length : ι → ℕ
  tiles : ∀ j, Fin (length j + 2) → (Deck (Parcel.home W) I (fun _ => ()) () S D T L)
  start : ι → X
  words : Scripts ι B I
  times : Windows D words
  mark : MarkSlot words → (Deck (Parcel.home W) I (fun _ => ()) () S D T L)
  paths : Paths (display (Parcel.home W) I (fun _ => ()) () S D T L) (pinSlot X I a₁) length tiles
  at_seed : ∀ j, ((seedAt (display (Parcel.home W) I (fun _ => ()) () S D T L) (pinSlot X I v))) (q₀ j) (seed j)
  pass : ∀ j, ((TraceTo (display (Parcel.home W) I (fun _ => ()) () S D T L)
    (pinSlot X I a₁) (pinSlot X I a₂) Y))
    (seed j) (length j) (tiles j)
  show_all : coversLive (display (Parcel.home W) I (fun _ => ()) () S D T L)
    (pinSlot X I a₁) (pinSlot X I a₂) Y₁ (m := length) tiles
  origin : ∀ j, ((display (Parcel.home W) I (fun _ => ()) () S D T L) (Paths.start tiles j)).enters.2 = start j
  roster : JumpRoster (Parcel.home W) I (fun _ => ()) () S D T L (Paths.used tiles)
    (replay (Parcel.home W) δ D start words) times mark
  ticket : assigned tiles mark (crew words)
  spells : Spelling δ (Parcel.home W) (replay (Parcel.home W) δ D start words) (crew words) words (Equiv.refl _)

end AH.Census.Group
