module

public import Pairing.EditionLift
public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constant-radius cell tests on an arbitrary finite physical ensemble -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

def farSet (d : C → C → ℕ) (r : ℕ) (S : Finset C) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (r+1)+(r+1) < d x y

def UniformTest (μ : Mean Ω) (d : C → C → ℕ) (r : ℕ) (P : Ω → C → Prop) (a : ℝ) :=
  ∀ S, farSet d r S → μ (fun o => bit (∀ i ∈ S, P o i)) ≤ a^S.card

theorem farSet.down {T : Finset C} (h : farSet d r S) (ht : T ⊆ S) : farSet d r T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem UniformTest.rare [Fintype C] (h : UniformTest μ d r P a)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (he : a ≤ p^(r+1)) :
    Rare μ d (fun o => univ.filter (P o)) p := by
  let E := fun o (s : Spot C) => s.1 = r ∧ P o s.2
  refine ⟨E,r+1,⟨fun _ _ hs => Nat.lt_succ_of_le hs.1.le,
    fun o x hx => ⟨r,rfl,(mem_filter.mp hx).2⟩⟩,?_⟩
  intro T ht
  by_cases hT : ∀ s ∈ T, s.1 = r
  · have hi : Set.InjOn Prod.snd (T : Set (Spot C)) :=
      fun s hs t ht' heq => Prod.ext ((hT s hs).trans (hT t ht').symm) heq
    have hd : farSet d r (T.image Prod.snd) := by
      intro x hx y hy hxy
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hy
      simpa only [separate,rad,hT s hs,hT t ht'] using
        ht _ hs _ ht' (fun heq => hxy (congrArg Prod.snd heq))
    refine (μ.mono ?_).trans ((h _ hd).trans ?_)
    · intro o
      refine bit_mono (fun ho x hx => ?_)
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact (ho s hs).2
    rw [card_image_of_injOn hi,← prod_const,fee]
    refine prod_le_prod₀ (fun _ _ => ha) fun s hs => ?_
    rw [rad,hT s hs]
    exact he
  have hz (o) : seen E T o = 0 := bit_false fun ho => hT fun s hs => (ho s hs).1
  rw [funext hz,Mean.const]
  exact fee_pos hp _

end AH.Veil
