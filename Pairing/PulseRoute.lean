module

public import Pairing.PulseUnion
public import Pairing.TripToll
public import Pairing.TripGrade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The canonical moving pieces of one timed path on a physical clock -/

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
local notation "α₁" => scanDial j S T t β h
local notation "Ω" => timing α₁ A δ x w
local notation "κ₁" => hop α₁ A δ x w
local notation "Λ₁" => lines δ t U μ β T'
local notation "π₁" => pulses α₁ A δ x w
local notation "ℛ" => (Finset.image g univ)

def spells (j : J ↪ X) (S : Finset (Coord n)) (T : Record X (side n))
    (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I) (h : ℕ)
    (z : Slots A w) (g : Steps w → Block X I n) :=
  Pulse.Family j S T A
    (fun l => invFun j (beforeBin A δ x w l.val + direction δ (w l.val)))
    (fun l => invFun j (beforeBin A δ x w l.val)) Subtype.val h (fun l => (z l).val) g

local notation "R₁" => spells j S T A δ x w h z g

omit [Fintype I] [Fintype X] in

theorem adjacent_hop (hw : strand j F c₀ A δ x w) (l : Steps w) :
    nextTo δ (j ((κ₁ l).arrival)) (j ((κ₁ l).departure)) := by
  obtain ⟨⟨k,hk,_⟩,⟨u,hu,_⟩⟩ := hw l
  have hi (r : J) : j (invFun j (j r)) = j r := congrArg j (leftInverse_invFun j.injective r)
  change nextTo δ (j (invFun j (beforeBin A δ x w l.val + direction δ (w l.val))))
    (j (invFun j (beforeBin A δ x w l.val)))
  rw [← hu,hi,hu,← hk,hi]
  rcases hv : w l.val with _|a
  · exact (l.property hv).elim
  apply Photo.reverse
  by_contra hn
  change ¬nextTo δ (j k) (near δ (j k) a) at hn
  have he := Field.bond_dir δ (j k) a
  rw [Field.bond,ite_eq_right hn] at he
  exact zero_ne_one he

theorem spells.unique {g' : Steps w → Block X I n} (a : R₁)
    (b : spells j S T A δ x w h z g') : g = g' :=
  funext fun l => (a l).unique (b l)

theorem spell (hb : ∀ l, Straight (A l)) (hz : Ω z ≠ 0) :
    ∃ g : Steps w → Block X I n, spells j S T A δ x w h z g :=
  Pulse.family I hb (fun l => (timing_support hz l).1)

theorem spells.recover {z' : Slots A w} {g' : Steps w → Block X I n}
    (a : R₁) (b : spells j S T A δ x w h z' g') (hd : Layout S A) (he : ℛ ⊆ univ.image g') :
    z = z' := by
  have hi := Pulse.Family.slots a b hd Subtype.val_injective he
  exact funext fun l => Fin.ext (congrFun hi l)

theorem spells.bill (a : R₁) (hd : Layout S A) (hw : strand j F c₀ A δ x w)
    (hs : Simple δ) (hz : Ω z ≠ 0) (hc : sameClock T T') :
    Pulse.Product Λ₁ ℛ (π₁ z) ∧ confined I S ℛ :=
  ⟨Pulse.Family.price a hd Subtype.val_injective hs (adjacent_hop hw (t := t) (β := β) (T := T)
    (S := S) (h := h)) hc (fun i => (timing_support hz i).2.1), Pulse.Family.inside a hd⟩

end Passage
end AH.Census.Group.Heat.Motion
