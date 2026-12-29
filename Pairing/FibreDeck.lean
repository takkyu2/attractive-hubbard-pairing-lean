module

public import Pairing.FibreGrant
public import Pairing.FibreStored

/-! # An interacting ensemble for a fixed exterior with a variable number of itineraries -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

def singly (w : I → Option Bool) := w = shut I ∨ ∃ i z, w = cut i z

structure Deck (u v : E → C) (p : Bool → C) (η : ℝ) where
  I : Type
  Y : Type
  X : Type
  R : Type
  names : Fintype I
  ends : Fintype Y
  tracks : Fintype X
  pairs : Fintype R
  d : Y → C
  K : I → Y → Option Bool → ℝ
  G : I → C → Prop
  D : ℕ
  α : ℝ
  terms : Terms u v p d K G D α η
  P : I → Pick Y → X → ℝ
  dice : ∀ i, Dice (P i)
  g : Graph I (Pick Y) X R
  o : I → ℕ
  dist : I → I → ℕ
  ord : Injective o
  near : ∀ i, Injective (dist i)
  a : I × I → ℝ
  V : (I → Pick Y) → (I → X) → Finset I → ℝ
  reads : Graph.localTo V
  bound : ∀ r w, singly w → raw K w r ≠ 0 → g.controlled a V (line r w)

attribute [instance] Deck.names Deck.ends Deck.tracks Deck.pairs

namespace Deck
variable (M : Deck u v p η)

abbrev Table := M.I → Pick M.Y → M.X
abbrev Flags := M.I × M.I → Bool
abbrev Record := M.I → Option (Pick M.Y)
abbrev Index := M.Table × M.Flags × M.Record
abbrev Perm := M.I ≃ M.Y

def hidden (t : M.Table) (z : M.Flags) := M.g.hidden M.o M.dist t z
def reading (t : M.Table) (z : M.Flags) (l : M.I → Pick M.Y) :=
  M.g.piece M.o M.dist M.a M.V l t z
def price (t : M.Table) := Roll.law (fun i => Roll.law (M.P i)) t
def rate (x : M.Index) := M.price x.1 * store (M.hidden x.1 x.2.1) (M.reading x.1 x.2.1) x.2.2
def kernel (x : M.Index) := locked (M.hidden x.1 x.2.1) x.2.2 M.K
def offer (x : M.Index) := free (M.hidden x.1 x.2.1) x.2.2 M.G

theorem price_nn (t : M.Table) : 0 ≤ M.price t := (rows M.dice).nonneg t

theorem rate_nn (x : M.Index) : 0 ≤ M.rate x :=
  mul_nonneg (M.price_nn _) (store_nn ..)

theorem grants (x : M.Index) :
    Terms u v p M.d (M.kernel x) (M.offer x) M.D M.α η := lock_terms M.terms _ _

end Deck
end AH.Fibre
