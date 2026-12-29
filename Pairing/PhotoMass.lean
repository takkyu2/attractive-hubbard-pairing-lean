module

public import Pairing.PhotoSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cut costs only the mass of the boundary stages -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "𝓥" => Fin (side n)

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

local notation "Ω" => rim S S' L
local notation "𝕎" => Limited δ T T' L W
local notation "𝕍" => Crop δ T T' L W S V
local notation "𝕍₂" => Crop δ T T' L W S' V'

theorem crop_sum {α : Type} [Fintype α] {b : ℝ} {f f₁ f₂ : α → 𝓥 → ℝ}
    {P : Finset α} {R : Finset 𝓥}
    (hh : ∀ x u, |f x u| ≤ b) (ha : ∀ x u, |f₁ x u| ≤ b) (hb : ∀ x u, |f₂ x u| ≤ b)
    (hp : ∀ x, x ∉ P → ∀ u, f x u - f₁ x u - f₂ x u = 0)
    (hr : ∀ u, u ∉ R → ∀ x, f x u - f₁ x u - f₂ x u = 0) :
    |mass f - mass f₁ - mass f₂| ≤ P.card * (R.card * (3*b)) := by
  let z (x : α) (u : 𝓥) := f x u - f₁ x u - f₂ x u
  have he : mass f - mass f₁ - mass f₂ = ∑ x ∈ P, ∑ u ∈ R, z x u := by
    simp only [mass,← sum_sub_distrib]
    change ∑ x, ∑ u, z x u = _
    rw [← sum_subset (subset_univ P) (fun x _ hx => sum_eq_zero (fun u _ => hp x hx u))]
    exact sum_congr rfl fun x _ =>
      (sum_subset (subset_univ R) (fun u _ hu => hr u hu x)).symm

  rw [he]
  have h (x) (u) : |z x u| ≤ 3*b := by
    apply (abs_sub _ _).trans
    apply (add_le_add ((abs_sub _ _).trans (add_le_add (hh x u) (ha x u))) (hb x u)).trans
    exact le_of_eq (by ring)
  have h₁ (x) : |∑ u ∈ R, z x u| ≤ R.card * (3*b) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := R) fun u _ => h x u)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := P) fun x _ => h₁ x)

omit [Fintype I] in
theorem separated (hh : 𝕎) (ha : 𝕍) (hb : 𝕍₂) (g : sameClock T T') (hl : localized δ T T' (S ∪ S') P)
    (hd : Disjoint S S') :
    |mass W.one - mass V.one - mass V'.one| ≤ P.card * ((Ω).card * (3*(1:ℝ))) ∧
    |mass W.two - mass V.two - mass V'.two| ≤
      (P ×ˢ P).card * ((Ω).card * (3*((4:ℝ)*L))) :=
  ⟨crop_sum hh.small ha.limited.small hb.limited.small
    (fun _ hx _ => off_site hh ha hb g hl hx) (fun _ hu => (off_time hh ha hb g hl hd hu).1),
    crop_sum hh.short ha.limited.short hb.limited.short
      (fun _ hr _ => off_pair hh ha hb g hl hr) (fun _ hu => (off_time hh ha hb g hl hd hu).2)⟩

end Photo
end AH.Census.Group
