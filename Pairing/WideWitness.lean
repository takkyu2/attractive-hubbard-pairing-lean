module

public import Pairing.FixedWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arbitrary radii on finite ensembles via a single witness at each site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

variable {f : Ω → C → ℕ → Prop}

def spread (d : C → C → ℕ) (k : ℕ) {S : Finset C} (j : ↥S → ℕ) :=
  ∀ x y : ↥S, x ≠ y → k*j x+k*j y < d x.val y.val

def Wide (μ : Mean Ω) (d : C → C → ℕ) (k : ℕ) (f : Ω → C → ℕ → Prop) (a : ℝ) :=
  ∀ (S : Finset C), S.Nonempty → ∀ (j : ↥S → ℕ), (∀ x, 0 < j x) → spread d k j →
    μ (fun o => bit (∀ x, f o x.val (j x))) ≤ a^(∑ x, j x)

def obstruction (f : Ω → C → ℕ → Prop) (o : Ω) (x : C) := ∃ r, 0 < r ∧ f o x r

theorem rescale {T : Finset (Spot C)} {b : C → ℕ}
    (hr : ∀ s ∈ T, rad s = k*b s.2) :
    fee p T = (p^k)^(∑ x : ↥(T.image Prod.snd), b x.val) := by
  have hi : Set.InjOn Prod.snd (T : Set (Spot C)) := by
    intro s hs t ht he
    have heq : s.1 + 1 = t.1 + 1 :=
      (hr _ hs).trans ((congrArg (fun x => k*b x) he).trans (hr _ ht).symm)
    exact Prod.ext (Nat.add_right_cancel heq) he
  have hh : (∑ x : ↥(T.image Prod.snd), b x.val) = ∑ x ∈ T.image Prod.snd, b x := by
    exact sum_attach (T.image Prod.snd) b
  rw [fee,prod_pow_eq_pow_sum,← pow_mul,hh,sum_image hi,mul_sum]
  exact congrArg (fun n : ℕ => p^n) (sum_congr rfl hr)

theorem Wide.rare [Fintype C] [Fintype Ω] (h : Wide μ d k f a)
    (hk : 0 < k) (ha : 0 ≤ a) (hp : 0 ≤ p) (he : a ≤ p^k) :
    Rare μ d (fun o => univ.filter (obstruction f o)) p := by
  have hw (o : Ω) (x : C) : ∃ j, obstruction f o x → 0 < j ∧ f o x j := by
    by_cases ho : obstruction f o x
    · obtain ⟨j,hj⟩ := ho
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hx => (ho hx).elim⟩
  choose b hb using hw
  let E := fun o (s : Spot C) => obstruction f o s.2 ∧ rad s = k*b o s.2
  let R := fun z : Ω × C => k*b z.1 z.2
  refine ⟨E,univ.sup R,⟨?_,?_⟩,?_⟩
  · intro o s hs
    exact Nat.lt_of_succ_le (hs.2.trans_le (le_sup (f := R) (mem_univ (o,s.2))))
  · intro o x hx
    have ho := (mem_filter.mp hx).2
    have hpos := Nat.mul_pos hk (hb o x ho).1
    exact ⟨k*b o x-1,ho,Nat.sub_add_cancel hpos⟩
  intro T ht
  by_cases ht₀ : T.Nonempty
  · by_cases hv : ∃ o, ∀ s ∈ T, E o s
    · obtain ⟨u,hu⟩ := hv
      let S := T.image Prod.snd
      let j := fun x : ↥S => b u x.val
      have hpos (x : ↥S) : 0 < j x := by
        obtain ⟨s,hs,hx⟩ := mem_image.mp x.property
        exact (hb u _ (hx ▸ (hu s hs).1)).1
      have hd : spread d k j := by
        intro x y hxy
        obtain ⟨s,hs,hx⟩ := mem_image.mp x.property
        obtain ⟨t,ht',hy⟩ := mem_image.mp y.property
        have hn : s ≠ t := fun heq => hxy (Subtype.ext
          (hx.symm.trans ((congrArg Prod.snd heq).trans hy)))
        have hz := ht s hs t ht' hn
        rw [separate,(hu s hs).2,(hu t ht').2,hx,hy] at hz
        exact hz
      refine (μ.mono ?_).trans ((h S (ht₀.image _) j hpos hd).trans ?_)
      · intro o
        refine bit_mono fun ho x => ?_
        obtain ⟨s,hs,hx⟩ := mem_image.mp x.property
        have hb' := Nat.eq_of_mul_eq_mul_left hk ((ho s hs).2.symm.trans (hu s hs).2)
        have hy := (hb o s.2 (ho s hs).1).2
        rw [hb',hx] at hy
        exact hy
      rw [rescale (b := b u) (k := k) fun s hs => (hu s hs).2]
      exact pow_le_pow_left₀ ha he _
    have hz (o) : seen E T o = 0 := bit_false fun ho => hv ⟨o,ho⟩
    rw [funext hz,Mean.const]
    exact fee_pos hp _
  rw [not_nonempty_iff_eq_empty.mp ht₀,fee,prod_empty]
  exact (μ.mono fun _ => bit_le _).trans_eq (μ.const 1)

end AH.Veil
