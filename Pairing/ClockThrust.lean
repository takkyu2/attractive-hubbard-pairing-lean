module

public import Pairing.ClockRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing ordinary move occupations gives exactly the position at the observed pin -/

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

local notation "R₁" => spells j S T A δ x w h z g
variable {v : Route X I A A'}

local notation "𝓒" => copy a A δ T' S t β x w z V
variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "d₀" => orderAt A w z
local notation "B₀" => beforeBin A δ x w
local notation "w₀" => location A δ x w z
local notation "R₀" => Ribbon S A L
local notation "π₀" => pinSlot X I

local notation "𝓧" => (pinSlot X I u₀,x₀)

theorem spells.pre (hp : R₁) (hw : strand j F c₀ A δ x w) (l : Steps w) :
    (g l).lower.site = B₀ l.val := by
  obtain ⟨⟨k,hk,_⟩,_⟩ := hw l
  have hm : (g l).lower.site = j (invFun j (B₀ l.val)) := (hp l).sites.1
  rw [hm,← hk,leftInverse_invFun j.injective k]

theorem spells.post (hp : R₁) (hw : strand j F c₀ A δ x w) (l : Steps w) :
    (g l).upper.site = B₀ l.val + direction δ (w l.val) :=
  (hp.read hw l).trans (congrArg (· + direction δ (w l.val)) (hp.pre hw l))

theorem spells.step (hp : R₁) (hw : strand j F c₀ A δ x w) (l : Steps w) :
    thrust (g l) 𝓧 = if d₀ l.val < u₀.val then
      Wire.pin (B₀ l.val + direction δ (w l.val)) x₀ - Wire.pin (B₀ l.val) x₀ else 0 := by
  have ht : markTime (g l) ≤ π₀ u₀ ↔ d₀ l.val < u₀.val := by
    rw [(hp l).when,(pins_strict X I).lt_iff_lt,move_time l]
    rfl
  simp only [thrust,Pulse.signal,ht,hp.pre hw l,hp.post hw l]
  split <;> simp

theorem copy.flow (hc : 𝓒) (r : R₀) (u₀ : Fin (side n)) (x₀ : X) :
    (∑ q ∈ V, thrust q (pinSlot X I u₀,x₀)) = Wire.pin (w₀ u₀) x₀ - Wire.pin x x₀ := by
  obtain ⟨_,hd,_,hw,g,hg,rfl⟩ := hc
  have hi := Pulse.Family.inj hg hd Subtype.val_injective
  rw [sum_image hi.injOn,← changes (w := w) (δ := δ) (x := x) r z (fun y => Wire.pin y x₀)]
  let f (b : B) := if d₀ b < u₀.val then
    Wire.pin (B₀ b + direction δ (w b)) x₀ - Wire.pin (B₀ b) x₀ else 0
  calc
    _ = ∑ l : Steps w, f l.val := sum_congr rfl fun l _ => hg.step hw l
    _ = _ := by
      rw [sum_over (fun b => w b ≠ none) f,before,sum_filter]
      apply sum_congr rfl
      intro b _
      by_cases he : w b = none
      · simp [he,f,direction]
      rw [ite_eq_left he]

end Passage
end AH.Census.Group.Heat.Motion
