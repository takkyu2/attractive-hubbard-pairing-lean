module

public import Pairing.Distribute
import Mathlib.Tactic.Ring

/-! # The two-color exponent in exchange units -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

variable [Fintype B] [Fintype J] {ν τ : ℝ}

def fills (S : Finset (Coord n)) (D : B → Bin n) :=
  Layout S D ∧ (univ.biUnion fun i => (D i).indices) = S

omit [Fintype J] in
theorem fills.sum (hd : fills S D) (f : Coord n → ℝ) :
    ∑ i, ∑ v ∈ (D i).indices, f v = ∑ v ∈ S, f v := by
  rw [← sum_biUnion (fun i _ j _ he => hd.1.dis i j he),hd.2]

omit [Fintype J] in
theorem fills.duration (hd : fills S D) (τ : ℝ) :
    ∑ i, Census.duration (D i).indices τ = Census.duration S τ := by
  have he : ∑ i, ((D i).indices.card:ℝ) = S.card := by simpa using hd.sum (fun _ => 1)
  simp only [Census.duration,← sum_mul,he]

def countedSite (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (τ : ℝ) (b : Bin n) :=
  ∑ j ∈ sites F c, measuredDensity e I F c S T L j τ b

def countedEdge (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (t β : ℝ) (b : Bin n) :=
  ∑ j ∈ sites F c, ∑ k ∈ sites F c, if nextTo δ (e j) (e k) then
    measured e I F c S T L j k t β b else 0

def observed (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (t U β ν : ℝ) (b : Bin n) :=
  (ν-4*Fintype.card I) * countedSite e I F c S T L (β*scale t U) b +
    countedEdge e δ F c S T L t β b

variable (hd : fills S D) (e F c T L)
include hd

theorem site_total (I : Type) [Fintype I] (τ : ℝ) :
    ∑ i, countedSite e I F c S T L τ (D i) =
      (∑ z : Deck e I F c S D T L, diagonalTime I T z.val) * (dt (side n)*τ) := by
  unfold countedSite measuredDensity
  rw [sum_comm]
  simp only [← sum_mul,hd.sum]
  rw [sum_time (I := I) (e := e) (F := F) (c := c) (S := S) (T := T) (L := L) (D := D)]

theorem edge_total (δ : I → X) (t β : ℝ) :
    ∑ i, countedEdge e δ F c S T L t β (D i) =
      (dt (side n)*β*t)^2 *
        ∑ z : 𝒟, ∑ w : 𝒟, contact δ T z.val w.val := by
  unfold countedEdge measured
  rw [sum_comm,← sum_contact (I := I) (e := e) (F := F) (c := c) (S := S)
    (D := D) (T := T) (L := L) δ,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases he : nextTo δ (e j) (e k) <;> simp only [he,ite_false,ite_true,← mul_sum,hd.sum,
    sum_const_zero,mul_zero]

theorem two_color (δ : I → X) (t U β ν : ℝ) :
    2 * mainCost δ t U (chem (Fintype.card I) t U ν) β T 𝒜 =
      ∑ i, observed e δ F c S T L t U β ν (D i) := by
  unfold observed mainCost
  rw [sum_add_distrib,← mul_sum,site_total e F c T L hd I,edge_total e F c T L hd δ,chem]
  unfold display
  ring

end AH.Census.Group
