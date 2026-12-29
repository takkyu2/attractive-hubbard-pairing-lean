module

public import Pairing.MistWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint estimates with a cost exponential in the physical radius of a cell witness -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

abbrev Spot (C : Type) := ℕ × C

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

def rad (s : Spot C) := s.1 + 1
def separate (d : C → C → ℕ) (s t : Spot C) := rad s + rad t < d s.2 t.2
def pack (d : C → C → ℕ) (S : Finset (Spot C)) :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → separate d s t
def seen (E : Ω → Spot C → Prop) (S : Finset (Spot C)) (o : Ω) :=
  bit (∀ s ∈ S, E o s)
def fee (p : ℝ) (S : Finset (Spot C)) := ∏ s ∈ S, p ^ rad s

def Joint (μ : Mean Ω) (d : C → C → ℕ) (E : Ω → Spot C → Prop) (p : ℝ) :=
  ∀ S, pack d S → μ (seen E S) ≤ fee p S

structure Cover (X : Ω → Finset C) (E : Ω → Spot C → Prop) (k : ℕ) : Prop where
  bound : ∀ o s, E o s → s.1 < k
  covers : ∀ o x, x ∈ X o → ∃ i, E o (i,x)

def Rare (μ : Mean Ω) (d : C → C → ℕ) (X : Ω → Finset C) (p : ℝ) :=
  ∃ E k, Cover X E k ∧ Joint μ d E p

theorem pack.down (h : pack d S) (ht : T ⊆ S) : pack d T :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem fee_pos (ha : 0 ≤ a) (S : Finset (Spot C)) : 0 ≤ fee a S :=
  prod_nonneg fun _ _ => pow_nonneg ha _

theorem fee_mono (hp : 0 ≤ p) (h : p ≤ q) (S : Finset (Spot C)) : fee p S ≤ fee q S :=
  prod_le_prod₀ (fun _ _ => pow_nonneg hp _) fun _ _ => pow_le_pow_left₀ hp h _

theorem Rare.down (h : Rare μ d X p) (hs : ∀ o, Y o ⊆ X o) : Rare μ d Y p := by
  obtain ⟨E,k,hc,hj⟩ := h
  exact ⟨E,k,⟨hc.bound,fun o x hx => hc.covers _ x (hs o hx)⟩,hj⟩

theorem Rare.weaken (h : Rare μ d X p) (hp : 0 ≤ p) (he : p ≤ q) :
    Rare μ d X q := by
  obtain ⟨E,k,hc,hj⟩ := h
  exact ⟨E,k,hc,fun S hs => (hj S hs).trans (fee_mono hp he _)⟩

end AH.Veil
