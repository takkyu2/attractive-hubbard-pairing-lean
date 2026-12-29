module

public import Pairing.OpenDecay
public import Pairing.CurrentError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regularity and decay along the interpolation in residual amplitudes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [LinearOrder α]
  {D : SqR ι} {x y : α → ι} {w : α → ℝ}

theorem link_cost (R : SqR ι) (he : D+R = insertHops D x y w) :
    Flux.cost R ≤ ∑ i, |w i| := by
  have hh := add_left_cancel he
  rw [hh,Flux.cost]
  trans ∑ i, ∑ j, ∑ k, |(((gather y)ᵀ * diagonal w) j k * gather x k i)|
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => abs_sum_le_sum_abs ..
  apply le_of_eq
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,gather,Matrix.of_apply,
    ite_mul,zero_mul,one_mul,mul_ite,mul_one,mul_zero,apply_ite (abs : ℝ → ℝ),abs_zero]
  simp_rw [show ∀ i, (∑ j, ∑ k, if x k = i then (if y k = j then |w k| else 0) else 0) =
      ∑ k, ∑ j, if x k = i then (if y k = j then |w k| else 0) else 0 from fun i => sum_comm]
  rw [sum_comm]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem insert_scaled {R : SqR ι} (he : D+R = insertHops D x y w) (a : ℝ) :
    D + a • R = insertHops D x y (a • w) := by
  rw [add_left_cancel he,insertHops,Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

variable {σ : Type} [LinearOrder σ] [Fintype σ] {P : σ → Piece} {u v : α → Ports P}
  {S : Finset α} {r p a : ℝ}

omit [Fintype σ] in
theorem Ordered.scaled (h : Ordered P u v w S r p) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Ordered P u v (a • w) S r p := by
  refine ⟨h.large,h.pos,h.small,h.pieces,h.internal,h.time,fun i => ?_⟩
  refine le_trans (sum_le_sum ?_) (h.localMass i)
  intro j _
  rw [price,price,mass,mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha.1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (zero_le_one.trans (factor_ge _ _ h.large _))

end AH.Wick.Clock

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Census Census.Group Wick

variable [Fintype σ] {L h : ℕ} {ν : ℝ}
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

theorem residuals (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (P z)) :
    Ordered P xs ys wt (calm Λ A) (Y^51) (localCeiling d₀ Y) ∧
    Flux.cost (remainder Λ A) ≤ charge I t β (spread I T A univ) := by
  have hy := dilate_spec ht hU
  obtain ⟨hr,hu,hs,hc⟩ := small_parameters ht hU hy hn hv hd
  rw [← hμ] at hc
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  have h₁ := cost hh hd' hi ht hβ hr hc
  have hw := timed δ t U μ β T
  constructor
  · refine ⟨hr,hp,hs,hq hu,hh.internal hw,fun i hi j _ => hh.temporal hw i hi j,?_⟩
    intro s
    refine (sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (outputs hh s)) (by positivity)).trans
      (local_charge ht hβ hy hg (hl s))
  refine (link_cost (D := basic P) (x := xs) (y := ys) (w := wt) _
    (hh.total.symm.trans (hh.listed hw))).trans ?_
  refine (sum_le_sum (s := univ) fun i _ => (mass_ge (impacted P xs) (enhanced P ys)
    wt _ hr i).trans ((charge_eq i).symm.le.trans (h₁ i))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size hh)) (by positivity)

end AH.Sweep.Panel
