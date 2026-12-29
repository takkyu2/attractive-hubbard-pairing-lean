module

public import Pairing.TrioBand
public import Pairing.RideSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting an aligned clock into four consecutive blocks of periods -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

variable {a b c d r s : ℕ} {τ : ℝ}
local notation "𝔗₁" => (Heat.Windows (Slot a) (Slot b) (Slot c) (Slot d) (Slot p))
local notation "𝔗₂" => (p = c+((a+b)+d))

def join (a b : ℕ) : Slot a ⊕ Slot b ≃ Slot (a+b) :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

def divide (h : 𝔗₂) : 𝔗₁ :=
  (Equiv.sumCongr (join a b) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (join (a+b) d)).trans <|
    (join c (a+b+d)).trans (Equiv.prodCongr (finCongr h.symm) (Equiv.refl _))

def RangeAt (f : Slot r → Slot p) (s : ℕ) :=
  ∀ j, (f j).1.val = s+j.1.val ∧ (f j).2 = j.2

theorem divide_first (h : 𝔗₂) : RangeAt (divide h).first c := fun _ => ⟨rfl,rfl⟩

theorem divide_second (h : 𝔗₂) : RangeAt (divide h).second (c+a) := by
  intro j
  exact ⟨Nat.add_assoc c a j.1.val |>.symm,rfl⟩

theorem divide_early (h : 𝔗₂) : RangeAt (divide h).early 0 := by
  intro j
  exact ⟨(Nat.zero_add _).symm,rfl⟩

theorem divide_late (h : 𝔗₂) : RangeAt (divide h).late (c+(a+b)) := by
  intro j
  exact ⟨(Nat.add_assoc c (a+b) j.1.val).symm,rfl⟩

end AH.Census.Group.Trio
