module

public import Pairing.RoundPoint
public import Pairing.DyadPlace
public import Pairing.ContactShort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Covering a collision by a charged observation in the same unit interval -/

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
local notation "t₀" => timed d u
local notation "s₀" => (fun b => before d (d b))
local notation "d₁" => Fintype.card I

def visitFee (d : B → ℕ) (u : B → ℝ) (a : ℝ) (w : Word B I) (b : B) :=
  if a ≤ timed d u b then lastFee d u b + move (w b) else 0

def visits (d : B → ℕ) (u : B → ℝ) (a : ℝ) (p : I → ℝ) (z : X) (w : Word B I) :=
  ∑ b, visitFee d u a w b * shade g p (timed d u b) (z + walked δ (before d (d b)) w)

omit [Fintype I] in
theorem visitFee_nn (b : B) : 0 ≤ visitFee d u a w b := by
  unfold visitFee; split; exact add_nonneg (last_nn _) (move_nn _); exact le_rfl

omit [Fintype I] in
theorem observe_site (hu : ∀ b, 0 ≤ u b) (h : S ∈ cuts d)
    (ht : elapsed u S < Θ) (ha : a ≤ elapsed u S) (w : Word B I) (δ : I → X) :
    ∃ b, S ⊆ s₀ b ∧ t₀ b - elapsed u S ≤ 1 ∧ 1 ≤ visitFee d u a w b ∧
      walked δ (s₀ b) w = walked δ S w := by
  obtain ⟨b,hb,ht',hf,he⟩ := next_paid hu h ht w
  refine ⟨b,hb,ht',?_,?_⟩
  · have hh : a ≤ t₀ b := ha.trans (elapsed_mono hu hb)
    rw [visitFee,ite_eq_left hh]
    rcases hf with h|h
    · rw [lastFee,ite_eq_left h]; exact le_add_of_nonneg_right (move_nn _)
    rw [move,ite_eq_right h]; exact le_add_of_nonneg_left (last_nn _)
  apply sub_eq_zero.mp
  rw [diff_walk hb]
  exact sum_eq_zero fun i hi => by rw [he i hi]; rfl

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

def clash (δ : I → X) (S : Finset B) (x : X) := ∃ j, z₀ j + walked δ S (v j) = x

local notation "κ₀" => clash z₀ v δ
local notation "p₀" => visits g d u a p
local notation "W₀" => (fun b : J × B => s₀ (Prod.snd b))
local notation "Y₀" => (fun b : J × B => z₀ (Prod.fst b) + walked δ (s₀ (Prod.snd b)) (v (Prod.fst b)))
local notation "D₀" => (fun b : J × B => visitFee d u a (v (Prod.fst b)) (Prod.snd b))

theorem exact_contact (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (ht : ∀ S ∈ 𝒮, S ∈ cuts d ∧ a ≤ elapsed u S ∧ 2*σ^2 ≤ Θ - elapsed u S)
    (ha : 4 ≤ a) (h₃ : Θ ≤ 4*(L:ℝ)^2) (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter κ₀ δ) w ∧ dest δ w = y) ≤
      (∑ j, p₀ (z₀ j) (v j)) / Real.exp (-(2*d₀)*1) * (8/σ)^d₁ := by
  have h₀ : Ordered 𝒮 :=
    fun S hS T hT => cuts_ordered d S (ht _ hS).1 T (ht _ hT).1
  have he : budget g W₀ Y₀ D₀ p u = ∑ j, p₀ (z₀ j) (v j) := by
    rw [budget,Fintype.sum_prod_type]; rfl
  rw [← he]
  refine short_contact g W₀ Y₀ D₀ κ₀ hp hu hl (fun _ => visitFee_nn _) hs hL h₀
    (fun S hS => (ht S hS).2.2) ?_ (fun _ _ => (elapsed_le hu _).trans h₃) ?_ y
  · intro b hb
    dsimp only [visitFee] at hb
    split at hb
    next h => exact ha.trans h
    exact (lt_irrefl _ hb).elim
  rintro S hS x ⟨j,rfl⟩
  obtain ⟨hS,hs',ht'⟩ := ht S hS
  have ht₀ : elapsed u S < Θ := sub_pos.mp ((by positivity : 0 < 2*σ^2).trans_le ht')
  obtain ⟨b,hb,ht'',hf,hw⟩ := observe_site hu hS ht₀ hs' (v j) δ
  exact ⟨(j,b),congrArg (z₀ j + ·) hw,hb,ht'',hf⟩

end AH.Census.Group.Heat.Motion
