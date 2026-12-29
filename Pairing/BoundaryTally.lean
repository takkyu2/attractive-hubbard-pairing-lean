module

public import Pairing.GateSets
public import Pairing.RectMoment
public import Pairing.PanelScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # A test of the background independent of any pin values chosen inside -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wire Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N n : ℕ} {R : Record X N}
  {S W : Finset (Fin N)} {P Q : Finset (Index X I)}
  {f g : Index X I → X} {a : ℝ}
local notation "Z₀" => Z δ t U μ β
local notation "π₀" => probMass δ t U μ β i

open Panel Wick.Patch Wick.Clock Wick.Clock.ArrayCore
variable {V : Finset X} {M : ℕ} {q H : ℝ}
local notation "𝒫" => gates V (head δ)
local notation "𝒬" => gates V (tail δ)
local notation "D₀" => (M * degree (Fintype.card I))

theorem gate_degree (δ : I → X) (w : Index X I → X) (hw : w = head δ ∨ w = tail δ)
    (h : V.card ≤ M) : ((gates V w).card:ℝ) ≤ D₀ := by
  have hc := (gates_size δ w hw V).trans (Nat.mul_le_mul_right _ h)
  unfold degree
  exact_mod_cast hc

theorem times_size {α ι : Type} {P : Finset α} {Q : Finset ι} {f : α → ι → ℝ} {y B : ℝ}
    (hp : (P.card:ℝ) ≤ y) (hq : (Q.card:ℝ) ≤ y) (hb : 0 ≤ B)
    (hf : ∀ i ∈ P, ∀ j ∈ Q, f i j ≤ B) : ∑ i ∈ P, ∑ j ∈ Q, f i j ≤ y^2*B := by
  have hy : 0 ≤ y := le_trans (by positivity) hp
  calc
    _ ≤ ∑ _ ∈ P, ∑ _ ∈ Q, B := sum_le_sum fun i hi => sum_le_sum fun j hj => hf i hi j hj
    _ = P.card*(Q.card*B) := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := by rw [sq,mul_assoc]; gcongr

def tally (δ : I → X) (t U μ β : ℝ) (i : I) (a : ℝ) (V : Finset X)
    (S : Finset (Fin N)) (R : Record X N) :=
  ∑ j ∈ gates V (head δ), ∑ k ∈ gates V (tail δ),
    rect δ t U μ β i R a S S (head δ k) (tail δ j)

local notation "T₀" => tally δ t U μ β i a V S

theorem tally_le (h : ∀ v w : Fin N, ∀ x y, (∑ R : Record X N, π₀ R *
    |distinctRead δ t U μ β i R v w x y|) ≤ 65*Z₀) (ha : 0 ≤ a)
    (hs : S.card * (dt N * a) ≤ 1) (hv : V.card ≤ M) :
    ∑ R, π₀ R * T₀ R ≤ D₀^2 * (65*Z₀) := by
  have hz := Z_pos δ t U μ β
  simp only [tally,Finset.mul_sum]
  rw [sum_comm]
  have commute (j : Index X I) :
      (∑ R : Record X N, ∑ k ∈ 𝒬, π₀ R * rect δ t U μ β i R a S S (head δ k) (tail δ j)) =
        ∑ k ∈ 𝒬, ∑ R : Record X N, π₀ R * rect δ t U μ β i R a S S (head δ k) (tail δ j) := sum_comm
  simp_rw [commute]
  refine times_size (gate_degree δ _ (.inl rfl) hv) (gate_degree δ _ (.inr rfl) hv)
    (by positivity) (fun j _ k _ => ?_)
  exact rect_cost h ha hs hs _ _

theorem tally_controls (hl : T₀ R ≤ H) (j) (hj : j ∈ 𝒫) (k) (hk : k ∈ 𝒬) :
    rect δ t U μ β i R a S S (head δ k) (tail δ j) ≤ H := by
  unfold tally at hl
  refine le_trans ?_ ((single_le_sum
    (fun _ _ => sum_nonneg fun _ _ => rect_nn ..) hj).trans hl)
  exact single_le_sum (fun _ _ => rect_nn ..) hk

end AH.Sweep
