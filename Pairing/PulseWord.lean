module

public import Pairing.PulseCopy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the word of a path from its set of moving pieces -/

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
local notation "𝓒₁" => copy a A δ T' S t β y₁ u₁ z₁ V'

theorem copy.inside (hc : 𝓒) : confined I S V := by
  obtain ⟨_,hd,_,_,g,hg,rfl⟩ := hc
  exact Pulse.Family.inside hg hd

theorem copy.unique (hc : 𝓒) (hc' : copy a A δ T' S t β x w z V') : V = V' := by
  obtain ⟨_,_,_,_,g,hg,rfl⟩ := hc
  obtain ⟨_,_,_,_,g',hg',rfl⟩ := hc'
  rw [hg.unique hg']

theorem spells.read (hp : R₁) (hw : strand j F c₀ A δ x w) (l : Steps w) :
    (g l).leaves.2 = (g l).enters.2 + direction δ (w l.val) := by
  obtain ⟨⟨k,hk,_⟩,⟨d,hd,_⟩⟩ := hw l
  have hi (r : J) : j (invFun j (j r)) = j r := congrArg j (leftInverse_invFun j.injective r)
  have hm := (hp l).sites
  dsimp only at hm
  rw [hm.1,hm.2,← hd,hi,hd,← hk,hi]

theorem copy.read (hc : 𝓒) (hs : Simple δ) (b : B) (q : Dir I) :
    w b = some q ↔ ∃ z ∈ V, (∃ v, z.lower.lo = pinSlot X I v ∧
      Wire.zIndex n v ∈ (A b).indices) ∧ z.leaves.2 = near δ z.enters.2 q := by
  obtain ⟨_,hd,_,hw,g,hg,rfl⟩ := hc
  constructor
  · intro he
    let l : Steps w := ⟨b,by simp [he]⟩
    refine ⟨g l,mem_image_of_mem g (mem_univ _),(hg l).start,?_⟩
    rw [hg.read hw l,show w l.val = some q from he]
    rfl
  rintro ⟨u,hu,⟨v,hv,hv'⟩,he⟩
  obtain ⟨l,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v',hv₁,hv₂⟩ := (hg l).start
  obtain rfl := (pins_strict X I).injective (hv.symm.trans hv₁)
  have hb : b = l.val := of_not_not fun hn => disjoint_left.mp (hd.dis _ _ hn) hv' hv₂
  rw [hb]
  have hc := hg.read hw l
  cases hx : w l.val with
  | none => exact (l.property hx).elim
  | some q' =>
    rw [hx] at hc
    exact congrArg some (hs.unique δ (g l).enters.2 (a₁ := q') (hc.symm.trans he))

theorem copy.word (hc : 𝓒) (hc' : 𝓒₁) (hs : Simple δ) (he : V = V') : w = u₁ := by
  funext b
  have eq (q : Dir I) : w b = some q ↔ u₁ b = some q := by rw [hc.read hs,hc'.read hs,he]
  cases hw : w b with
  | none =>
    cases hv : u₁ b with
    | none => rfl
    | some q => exact hw.symm.trans ((eq q).mpr hv)
  | some q => exact ((eq q).mp hw).symm

end Passage
end AH.Census.Group.Heat.Motion
