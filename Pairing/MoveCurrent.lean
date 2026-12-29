module

public import Pairing.WindingCut
public import Pairing.CurrentError
import Mathlib.Tactic.Ring

/-! # The current of a basic piece equals its signed displacement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Panel GibbsTrace

variable {X I : Type} [AddCommGroup X] {δ : I → X} {l : ℕ}
open Wick Wick.Clock Wick.Clock.ArrayCore
variable {n : ℕ} {σ : Type} (g : Spectral.Grid δ (side l)) (i : I) (z : X)
  (H : SqR (Grid n X)) (A : σ → Placed n X)
def home : Placed n X → X
  | .move _ d => d.site
  | .quiet s _ => s.site

def stride (δ : I → X) (i : I) : Placed n X → ℝ
  | .move s d => flow δ i s.site d.site
  | .quiet _ _ => 0

def gauge (P : Placed n X) (x : Grid n X) := pivot g i z x.2 (home P)

theorem balance (hd : Simple δ) (P : Placed n X) :
    ∑ j, (gauge g i z P (P.source H j) - gauge g i z P (P.target H j)) = stride δ i P := by
  cases P with
  | quiet s p =>
    change ∑ j, (gauge g i z (.quiet s p) (s.origin p j) -
      gauge g i z (.quiet s p) (s.pos j)) = 0
    cases p <;> simp [gauge,Span.origin,Span.pos,Span.before]
  | move s d =>
    change ∑ j, (gauge g i z (.move s d) (s.paired d j) -
      gauge g i z (.move s d) (s.column d j)) = flow δ i s.site d.site
    rw [sum_eq_single (Sum.inr (Fin.last d.len))]
    · change pivot g i z (s.paired d (.inr (Fin.last d.len))).2 d.site -
        pivot g i z d.site d.site = _
      rw [Span.paired_last,pivot_home g i z hd,pivot,add_sub_cancel_left]; rfl
    · rintro (j|j) _ h
      · exact sub_self _
      have he : j ≠ Fin.last d.len := fun he => h (congrArg _ he)
      simp [Span.paired,Span.column,he]
    simp

omit [AddCommGroup X] in
theorem primary_end (P : Placed n X) (u v : (P.tile H).Port) (he : P.primary H u v ≠ 0) :
    (P.target H v).2 = home P := by
  cases P with
  | quiet s p => exact (he rfl).elim
  | move s d =>
    change s.JoinedIdx d at u v
    change directed (H.submatrix s.pos d.pos) u v ≠ 0 at he
    cases v with
    | inl v => cases u <;> simp [directed] at he
    | inr v => rfl

def currentMatrix {α γ : Type} (δ : I → X) (i : I) (r : α → X) (c : γ → X)
    (M : Matrix α γ ℝ) := Matrix.of fun u v => flow δ i (r u) (c v) * M u v

def tangent (δ : I → X) (i : I) (M : SqR (Grid n X)) :=
  currentMatrix δ i Prod.snd Prod.snd M

def rowGauge (u : Labels H A) := gauge g i z (A u.1) (origin H A u)
def colGauge (u : Labels H A) := gauge g i z (A u.1) (position H A u)

variable [Fintype σ]

def signedMoves (δ : I → X) (i : I) (A : σ → Placed n X) := ∑ j, stride δ i (A j)

theorem net (hd : Simple δ) :
    (∑ u, rowGauge g i z H A u) - (∑ u, colGauge g i z H A u) = signedMoves δ i A := by
  rw [← sum_sub_distrib,Fintype.sum_sigma]
  exact sum_congr rfl (fun j _ => balance g i z H hd (A j))

variable [LinearOrder σ] {H A} {R : Pins n X}

local notation "B₀" => basic (pieces H A)
local notation "Δ" => currentMatrix δ i (Prod.snd ∘ origin H A) (Prod.snd ∘ position H A)

theorem baseline (hd : Simple δ) (hh : Tiled R H A) :
    Flux.shift B₀ (Δ B₀) (rowGauge g i z H A) (colGauge g i z H A) = 0 := by
  ext u v
  rw [Flux.shift_apply,currentMatrix,Matrix.of_apply,Matrix.zero_apply]
  by_cases he : B₀ u v = 0
  · rw [he,mul_zero,mul_zero,sub_self]
  apply sub_eq_zero.mpr
  congr 1
  obtain ⟨s,u⟩ := u
  obtain ⟨t,v⟩ := v
  by_cases ht : s = t
  · subst t
    let a := (A s).source H u
    let b := (A s).target H v
    change flow δ i a.2 b.2 = pivot g i z a.2 (home (A s)) - pivot g i z b.2 (home (A s))
    by_cases hx : a.2 = b.2
    · rw [hx,flow_self hd,sub_self]
    rw [← hh.core,Matrix.add_apply,primary,blockDiagonal'_apply_eq] at he
    have hp : (A s).primary H u v ≠ 0 := by
      intro hp
      apply he
      change backbone R a b + (A s).primary H u v = 0
      rw [by_site hx,hp,zero_add]
    have hw : b.2 = home (A s) := primary_end H (A s) u v hp
    rw [hw,pivot_home g i z hd,pivot,add_sub_cancel_left]
  exact (he (blockDiagonal'_apply_ne _ _ _ ht)).elim

end AH.Sweep.Beacon
