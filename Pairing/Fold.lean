module

public import Pairing.Capacity
public import Pairing.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Folding a periodic box onto a Neumann box -/

@[expose] public section
noncomputable section
open Classical Finset

namespace AH.Spectral

variable {X I : Type} [AddCommGroup X] {n L w : ℕ} [NeZero L] [NeZero w]

structure Grid (δ : I → X) (L : ℕ) where
  lay : Torus I L ≃+ X
  along : ∀ i, lay (axis L i) = δ i

def plane (n : ℕ) : Grid (square n) (side n) where
  lay := {
    toFun := fun x => (x false, x true)
    invFun := fun x i => if i then x.2 else x.1
    left_inv := by intro x; funext i; cases i <;> rfl
    right_inv := by intro x; rfl
    map_add' := fun _ _ => rfl }
  along := by intro i; cases i <;> simp [axis,square]

def cube (n : ℕ) : Grid (cubic n) (side n) where
  lay := AddEquiv.refl _
  along := by intro i; funext j; simp [cubic,axis,Pi.single_apply]

abbrev Box (I : Type) (w : ℕ) := I → Fin w

def fold (x : ZMod (2*w)) : Fin w :=
  ⟨min x.val (2*w-1-x.val), by
    have := x.val_lt
    have := NeZero.pos w
    omega⟩

theorem fold_first (x : Fin w) : fold (x.val : ZMod (2*w)) = x := by
  ext
  simp only [fold,ZMod.val_natCast_of_lt (show x.val < 2*w by omega)]
  omega

theorem fold_step (x : ZMod (2*w)) :
    (fold (x+1)).val = (fold x).val ∨
    (fold (x+1)).val = (fold x).val + 1 ∨
    (fold x).val = (fold (x+1)).val + 1 := by
  have hx := x.val_lt
  have hw := NeZero.pos w
  have : Fact (1 < 2*w) := ⟨by omega⟩
  simp only [fold,ZMod.val_add,ZMod.val_one]
  rcases lt_or_eq_of_le (show x.val+1 ≤ 2*w by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [h,Nat.mod_self]; omega

def place (L : ℕ) (v : Box I w) : Torus I L := fun i => ((v i).val : ZMod L)

omit [NeZero w] [NeZero L] in
theorem place_inj (hw : w ≤ L) : Function.Injective (place (I := I) (w := w) L) := by
  intro v u h
  funext i
  have e := congrArg ZMod.val (congrFun h i)
  simp only [place,ZMod.val_natCast_of_lt (lt_of_lt_of_le (v i).isLt hw),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (u i).isLt hw)] at e
  exact Fin.ext e

def folding (L : ℕ) (x : Torus I (2*w)) : Torus I L := place L (fun i => fold (x i))

theorem folding_place (L : ℕ) (v : Box I w) :
    folding L (place (2*w) v) = place L v := by
  funext i
  simp [folding,place,fold_first]

theorem folding_edge (L : ℕ) (x : Torus I (2*w)) (i : I) :
    folding L (x + axis (2*w) i) = folding L x ∨
    folding L (x + axis (2*w) i) = folding L x + axis L i ∨
    folding L x = folding L (x + axis (2*w) i) + axis L i := by
  rcases fold_step (x i) with h|h|h
  · left; funext j
    by_cases he : j = i
    · subst j; simp [axis,folding,place,h]
    simp [axis,folding,place,he]
  · right; left; funext j
    by_cases he : j = i
    · subst j; simp [axis,folding,place,h]
    simp [axis,folding,place,he]
  · right; right; funext j
    by_cases he : j = i
    · subst j; simp [axis,folding,place,h]
    simp [axis,folding,place,he]

variable {δ : I → X} (g : Grid δ L)

def Grid.sites (g : Grid δ L) (v : Box I w) := g.lay (place L v)
def Grid.tile (g : Grid δ L) (x : Torus I (2*w)) := g.lay (folding L x)

omit [NeZero w] [NeZero L] in
theorem Grid.sites_inj (hw : w ≤ L) : Function.Injective (g.sites (w := w)) :=
  g.lay.injective.comp (place_inj hw)

omit [NeZero L] in
theorem Grid.tile_place (v : Box I w) : g.tile (place (2*w) v) = g.sites v := by
  rw [Grid.tile,folding_place]; rfl

omit [NeZero L] in
theorem Grid.tile_edge (x : Torus I (2*w)) (i : I) :
    g.tile (x + axis (2*w) i) = g.tile x ∨
    g.tile (x + axis (2*w) i) = g.tile x + δ i ∨
    g.tile x = g.tile (x + axis (2*w) i) + δ i := by
  rcases folding_edge L x i with h|h|h
  · left; rw [Grid.tile,h]; rfl
  · right; left; rw [Grid.tile,h,map_add,g.along]; rfl
  · right; right; rw [Grid.tile,h,map_add,g.along]; rfl

end AH.Spectral
