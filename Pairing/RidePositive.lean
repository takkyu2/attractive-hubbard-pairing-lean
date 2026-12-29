module

public import Pairing.RideCopy
public import Pairing.RetainCommon
import Mathlib.Tactic.Linarith

/-! # Each original jump time lies in the support of a padded scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())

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
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝙶" => (F₇.words j₀)
local notation "𝙸" => (assignedTimes F₇.times j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚎" => (F₇.place u₁)
local notation "𝚒" => (subslots d₁ 𝙸)
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable [Nonempty J] {e₆ : J ↪ X} {c₆ : J → Prop}
local notation "𝚤" => (GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
local notation "𝚥" => (Sweep.lost T*(β*U/2) ≤ η/dilate t U)
local notation "𝚦" => (timing (scanDial e₆ S₁ T t β h) 𝚊 δ (𝚎 j₀) 𝚗 𝚒)

include g₁ in
theorem Fleet.time_positive (r : Retain e₆ e₉ c₆ c₉ True ())
    (ht : 0 < t) (hβ : 0 < β) (hg : 𝚤) (hl : 𝚥) (hη : 0 < η) (he : η ≤ 1/2) :
    𝚦 ≠ 0 := by
  rw [r.lift_timing (F₇.strand_band g₁)]
  apply prod_ne_zero_iff.mpr
  intro l _
  have hi := (F₇.spells_band g₁ l).window
  have ha := (sweep_amplitude ht hβ hg hl hη hi).1
  have hp := lt_of_lt_of_le (mul_pos (by linarith only [he] : 0 < 1-η)
    (amplitude_pos _ _ _ _ _ ht hβ hi)) ha
  have hn := (pow_pos hp 2).ne'
  rw [split_time (u := 𝚒 l) hi] at hn
  exact (mul_ne_zero_iff.mp hn).2

end AH.Census.Group
