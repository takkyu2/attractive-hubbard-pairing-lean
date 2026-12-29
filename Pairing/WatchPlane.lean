module

public import Pairing.DyadRings
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact with a tested collection of moving walks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "s₀" => (fun b => before d (d b))
local notation "d₁" => Fintype.card I

def due (d : B → ℕ) (u : B → ℝ) (a : ℝ) (b : B) :=
  if a ≤ timed d u b then u b else 0

def wake (d : B → ℕ) (u : B → ℝ) (a : ℝ) (p : I → ℝ) (z : X) (w : Word B I) :=
  ∑ b, due d u a b * shade g p (timed d u b) (z + walked δ (before d (d b)) w)

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

def collision (S : Finset B) (x : X) :=
  ∃ j, mileage g (z₀ j + walked δ S (v j) - x) ≤ 1

local notation "κ₀" => collision g z₀ v
local notation "p₀" => wake g d u a p
local notation "W₀" => (fun b : J × B => s₀ (Prod.snd b))
local notation "Y₀" => (fun b : J × B => z₀ (Prod.fst b) + walked δ (s₀ (Prod.snd b)) (v (Prod.fst b)))
local notation "D₀" => (fun b : J × B => due d u a (Prod.snd b))

theorem group_contact [Nonempty I] (h₂ : d₁ = 2) (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hM : M ≤ L) (hm : mesh I u ≤ floorMass I/(4*M^d₁)) (hd : ∀ i, 8*M*|p i| ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L)
    (ht : ∀ S ∈ 𝒮, S ∈ cuts d ∧ a ≤ elapsed u S ∧ 2*σ^2 ≤ Θ - elapsed u S ∧
       elapsed u S + 4*M^2 ≤ Θ)
    (ha : 4 ≤ a) (h₃ : Θ ≤ 4*(L:ℝ)^2)
    (hi : Function.Injective d) (hc : ∀ b, u b ≤ 1)
    (hn : 0 < m) (hh : ∀ j, 1 ≤ h j) (hgap : ∀ j, 2*h j ≤ h (j+1))
    (hw : ∀ j < 2*m, h j ≤ M ∧ K+1 ≤ slowness I * h j)
    (hv : ∀ j, rhythm d u h m K (v j)) (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter κ₀ δ) w ∧ dest δ w = y) ≤
      (∑ j, p₀ (z₀ j) (v j)) / (m * nearMass I (K+1+1)) * (8/σ)^d₁ := by
  have h₀ : Ordered 𝒮 :=
    fun S hS T hT => cuts_ordered d S (ht _ hS).1 T (ht _ hT).1
  have he : budget g W₀ Y₀ D₀ p u = ∑ j, p₀ (z₀ j) (v j) := by
    rw [budget,Fintype.sum_prod_type]; rfl
  rw [← he]
  refine planar_contact g W₀ Y₀ D₀ κ₀ h₂ hp hu hl ?_ hM hm hd hs hL h₀
    (fun S hS => (ht S hS).2.2.1) ?_ (fun b _ => (elapsed_le hu _).trans h₃) hn ?_ y
  · intro b; dsimp [due]; split; exact hu _; exact le_rfl
  · intro b hb
    dsimp only [due] at hb
    split at hb
    next h => exact ha.trans h
    exact (lt_irrefl _ hb).elim
  rintro S hS x ⟨j,hj⟩
  obtain ⟨hS,ht',_,ht''⟩ := ht S hS
  refine (hv j).rings g W₀ Y₀ D₀ hi hu hc hS hh hgap hw ht'' hj
    (e := fun b => (j,b)) (fun _ _ e => (Prod.mk.inj e).2) ?_
  intro b hb _
  exact ⟨rfl,le_of_eq (ite_eq_left (by linarith only [ht',hb])).symm,rfl⟩

end AH.Census.Group.Heat.Motion
