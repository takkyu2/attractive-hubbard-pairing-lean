module

public import Pairing.VeilOptions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds on all disjoint choices give a joint exponential witness estimate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable {R : Type} {U : Spot C → Finset R} {P : Ω → Spot C → R → Prop}
    {w : Spot C → R → ℝ}

theorem grouped (hn : ∀ s, ∀ z ∈ U s, 0 ≤ w s z)
    (hp : ∀ s, ∑ z ∈ U s, w s z ≤ p ^ rad s)
    (h : ∀ S, pack d S → ∀ i : Options U S,
      μ (fun o => bit (∀ j : ↥S, P o j.val (i j).val)) ≤ ∏ j, w j.val (i j).val) :
    Joint μ d (marked U P) p :=
  fun S hs => (options (h S hs)).trans (prod_le_prod₀
    (fun s _ => sum_nonneg (hn s)) (fun _ _ => hp _))

theorem different (hd : Measure d) (place : R → C)
    (hu : ∀ s, ∀ z ∈ U s, d (place z) s.2 ≤ rad s)
    (hs : pack d S) (i : Options U S) :
    Injective fun j => (i j).val := by
  intro j k he
  by_contra hn
  change (i j).val = (i k).val at he
  have hx := hu _ _ (i j).property
  have hy := hu _ _ (i k).property
  have hz := hd.tri j.val.2 (place (i j)) k.val.2
  rw [hd.symm j.val.2 (place (i j)),he] at hz
  rw [he] at hx
  exact (hs _ j.property _ k.property (mt Subtype.ext hn)).not_ge
    (hz.trans (Nat.add_le_add hx hy))

theorem Joint.pair {Ω' : Type} {ν : Mean Ω'} {m : Ω → Mean Ω'}
    {A : Ω' → Spot C → Prop} (he : ν = μ.bind m) (h : ∀ o, Joint (m o) d A p) :
    Joint ν d A p := by
  intro S hs
  rw [he]
  exact (μ.mono (fun o => h o S hs)).trans_eq (μ.const _)

end AH.Veil
