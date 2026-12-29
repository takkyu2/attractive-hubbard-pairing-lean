module

public import Pairing.PhotoWake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The change in the physical exponent as two arrays of local increments -/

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
local notation "ℛ" => finePins I T
local notation "ℛ₂" => finePins I T'
local notation "K₁" => Tiled ℛ M A
local notation "K₂" => Tiled ℛ₂ M' A'
local notation "Δ" => dt (side n)
local notation "𝓥" => Fin (side n)
local notation "h₄" => short T A L
local notation "h₅" => short T' A' L


variable [Fintype σ] [Fintype τ]

structure Film (X : Type) (n : ℕ) where
  one : X → Fin (side n) → ℝ
  two : X × X → Fin (side n) → ℝ

def film (δ : I → X) (T T' : Record X (side n)) (A : σ → Block X I n) (A' : τ → Block X I n) :
    Film X n :=
  ⟨fun x u => day T' A' x u - day T A x u,
    fun r u => bond δ T' A' r u - bond δ T A r u⟩

def mass {α : Type} [Fintype α] (f : α → Fin (side n) → ℝ) := ∑ a, ∑ u, f a u

def Film.value (W : Film X n) (t U μ β : ℝ) :=
  (2 * Δ * β * (μ+U/2)) * mass W.one + (Δ * β * t)^2 * mass W.two

theorem value (δ : I → X) (T T' : Record X (side n)) (A : σ → Block X I n)
    (A' : τ → Block X I n) (t U μ β : ℝ) : (film δ T T' A A').value t U μ β =
    2*mainCost δ t U μ β T' A' - 2*mainCost δ t U μ β T A := by
  rw [total,total]
  simp only [Film.value,film,mass,sum_sub_distrib]
  ring

structure Limited (δ : I → X) (T T' : Record X (side n)) (L : ℕ) (W : Film X n) : Prop where
  small : ∀ x u, |W.one x u| ≤ 1
  short : ∀ r u, |W.two r u| ≤ 4*L
  first : ∀ x u, W.one x u ≠ 0 → affected δ T T' L x u
  both : ∀ r u, W.two r u ≠ 0 → affected δ T T' L r.1 u ∧ affected δ T T' L r.2 u

theorem bond_le (h : K₁) (l : h₄) (δ : I → X) (r : X × X) (u : 𝓥) :
    0 ≤ bond δ T A r u ∧ bond δ T A r u ≤ 4*L := by
  unfold bond
  split
  · exact shared_le h l _ _ _
  exact ⟨le_rfl,by positivity⟩

theorem two_zero (h : K₁) (h' : K₂) (g : sameClock T T') {r : X × X}
    (hx : agrees T T' A A' r.1 u) (hy : agrees T T' A A' r.2 u) :
    (film δ T T' A A').two r u = 0 := by
  simp only [film,bond,same_shared h h' g hx hy,sub_self]

theorem limited (h : K₁) (h' : K₂) (hl : h₄) (hl' : h₅) (g : sameClock T T')
    (hh : ∀ x u, unchanged T T' x u L → agrees T T' A A' x u) :
    Limited δ T T' L (film δ T T' A A') := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x u
    obtain ⟨a,b⟩ := day_le h x u
    obtain ⟨c,d⟩ := day_le h' x u
    exact abs_le.mpr ⟨by dsimp [film]; linarith,by dsimp [film]; linarith⟩
  · intro r u
    obtain ⟨a,b⟩ := bond_le h hl δ r u
    obtain ⟨c,d⟩ := bond_le h' hl' δ r u
    exact abs_le.mpr ⟨by dsimp [film]; linarith,by dsimp [film]; linarith⟩
  · intro x u hn
    apply affected.here
    intro he
    exact hn (sub_eq_zero.mpr (same_day h h' g (hh _ _ he)).symm)
  intro r u hn
  have he : nextTo δ r.1 r.2 := by
    by_contra hw
    exact hn (by simp [film,bond,hw])
  by_cases hx : unchanged T T' r.1 u L
  · have hy : ¬ unchanged T T' r.2 u L := fun hy =>
      hn (two_zero h h' g (hh _ _ hx) (hh _ _ hy))
    exact ⟨⟨r.2,hy,.inr (reverse he)⟩,affected.here hy⟩
  exact ⟨affected.here hx,⟨r.1,hx,.inr he⟩⟩

end Photo
end AH.Census.Group
