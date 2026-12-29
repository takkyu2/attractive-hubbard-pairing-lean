module

public import Pairing.RoundPrice
public import Pairing.WatchPlane
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # From coincidences to excluded nearest neighbours and clipped lists -/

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
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)
local notation "κ₀" => clash z₀ v δ
local notation "W₀" => (fun b => walked δ b)

def expand (δ : I → X) (k : J × Option (Dir I)) := z₀ k.1 + direction δ k.2

def shadowWord (k : J × Option (Dir I)) := v k.1

omit [Fintype I] [Fintype J] [Fintype B] in
theorem expand_covers {j : J}
    (h : x = z₀ j + W₀ S (v j) ∨ nextTo δ x (z₀ j + W₀ S (v j))) :
    clash (expand z₀ δ) (shadowWord v) δ S x := by
  rcases h with h|h
  · exact ⟨(j,none),by simp [expand,shadowWord,direction,h]⟩
  obtain ⟨⟨⟨y,i⟩,b⟩,hx,hy⟩ := h
  refine ⟨(j,some (i,!b)),?_⟩
  change z₀ j + AH.offset δ (i,!b) + W₀ S (v j) = x
  rw [add_right_comm,hy,hx]
  cases b <;> simp [AH.offset,src,dst]

omit [Fintype J] [Fintype B] [NeZero L] in
theorem clash_collision (h : clash z₀ v δ S x) : collision g z₀ v S x := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j,by rw [sub_self,miles_self]; exact Nat.zero_le _⟩

variable {J₀ : ℝ}

theorem listed_contact (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (ht : ∀ S ∈ 𝒮, S ∈ cuts d ∧ a ≤ elapsed u S ∧ 2*σ^2 ≤ Θ - elapsed u S)
    (ha : 4 ≤ a) (h₃ : Θ ≤ 4*(L:ℝ)^2)
    (hv : ∀ j, paced d u J₀ (v j)) (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter κ₀ δ) w ∧ dest δ w = y) ≤
      (∑ j, listed g d u a J₀ p (z₀ j) (v j)) / Real.exp (-(2*d₀)*1) * (8/σ)^d₁ := by
  simp only [listed,hv,ite_true]
  exact exact_contact g z₀ v hp hu hl hs hL ht ha h₃ y

omit [NeZero L] [Fintype J] in
theorem planar_clash (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter κ₀ δ) w ∧ dest δ w = y) ≤
      restricted (drift p) u
        (fun w => hit 𝒮 (encounter (collision g z₀ v) δ) w ∧ dest δ w = y) := by
  refine restricted_le (drift_nn hp) hu ?_
  rintro w ⟨⟨S,hS,h⟩,hy⟩
  exact ⟨⟨S,hS,clash_collision g z₀ v h⟩,hy⟩

end AH.Census.Group.Heat.Motion
