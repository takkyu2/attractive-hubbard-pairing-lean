module

public import Pairing.Quantitative
public import Pairing.Reinsert
public import Pairing.WeightedPort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Weighted pointwise inverse on the physical sweep -/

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

open Census Census.Group

local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

theorem power_margin {d : ℕ} {b : ℝ} (hd : 48*degree d ≤ b) :
    2 * ((b^10)^2 * b^51 * localCeiling d b) ≤ 1 := by
  have hm := degree_one d
  have h₁ : 1 ≤ b := by linarith
  have hp := zero_lt_one.trans_le h₁
  rw [localCeiling,show 2 * ((b^10)^2 * b^51 * (24*degree d/b^99)) =
    48*degree d/b^28 by field_simp; ring]
  exact (div_le_one (by positivity)).mpr
    (hd.trans ((pow_one b).symm.le.trans (pow_le_pow_right₀ h₁ (by decide))))

abbrev Node (X I : Type) [Fintype X] [Fintype I] (N : ℕ) :=
  Grid (Depth N (width X I)) X

structure Moderate (δ : I → X) (T : Record X N) (t U μ β : ℝ)
    (A : σ → Placed (Depth N (width X I)) X) (g : Node X I N → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ g i
  tile : ∀ z, ∀ u v : ((A z).tile (lines δ t U μ β T)).Port,
    g ((A z).target (lines δ t U μ β T) u) ≤ b * g ((A z).source (lines δ t U μ β T) v)
  step : ∀ u v, lines δ t U μ β T u v ≠ 0 → g u ≤ b * g v

theorem Moderate.adapted {g : Node X I N → ℝ} {b : ℝ} (hg : Moderate δ T t U μ β A g b)
    (hb : 1 ≤ b) :
    Adapted P xs ys (g ∘ position Λ A) (g ∘ origin Λ A) b := by
  refine ⟨fun i => hg.nonneg _,fun i => hg.nonneg _,hb,?_,fun k => hg.step _ _ (nonzero k)⟩
  rintro ⟨s,i⟩ ⟨z,j⟩ he
  change s = z at he
  subst z
  exact hg.tile _ _ _

open GibbsTrace

variable {H : SqR (Node X I N)}

local notation "Q" => pieces H A
local notation "ι" => recode Λ H A
local notation "xt" => ((recode Λ H A) ∘ xs)
local notation "yt" => ((recode Λ H A) ∘ ys)

theorem Moderate.converted {g : Node X I N → ℝ} {b : ℝ}
    (hg : Moderate δ T t U μ β A g b) (hb : 1 ≤ b) :
    Adapted Q xt yt (g ∘ position H A) (g ∘ origin H A) b := by
  refine ⟨fun i => hg.nonneg _,fun i => hg.nonneg _,hb,?_,?_⟩
  · intro i j he
    obtain ⟨i,rfl⟩ := (ι).surjective i
    obtain ⟨j,rfl⟩ := (ι).surjective j
    simp only [Function.comp_apply,recode_position,recode_origin]
    exact (hg.adapted hb).tile i j he
  intro i
  simp only [Function.comp_apply,recode_origin,recode_position]
  exact hg.step _ _ (nonzero i)

theorem linked_inverse [Fintype σ] {L h : ℕ} {ν : ℝ} (hc' : PrimaryChange A Λ H)
    (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (Q z))
    {g : Node X I N → ℝ} (hm : Moderate δ T t U μ β A g (Y^10))
    (i j : Labels H A) :
    |(pulled H A (backbone ℛ + H))⁻¹ i j| * g (position H A i) ≤
      2 * Y^163 * g (origin H A j) := by
  have hy := dilate_spec ht hU
  obtain ⟨hr,hu,hs,hc⟩ := small_parameters ht hU hy hn hv hd
  rw [← hμ] at hc
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  have h₁ := cost hh hd' hi ht hβ hr hc
  have ht' := timed δ t U μ β T
  have ho : Ordered Q xt yt wt (calm Λ A) (Y^51) (localCeiling d₀ Y) := by
    refine recode_ordered hh ht' hr hp hs (hq hu) ?_
    intro s
    refine (sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (outputs hh s)) (by positivity)).trans
      (local_charge ht hβ hy hg (hl s))
  rw [hc'.listed hh ht']
  exact (ho.decay (hm.converted (one_le_pow₀ hg.wide)) (power_margin hd) i j).trans_eq
    (by rw [Function.comp_apply]; ring)

theorem inverse [Fintype σ] {L h : ℕ} {ν : ℝ} (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (P z))
    {g : Node X I N → ℝ} (hm : Moderate δ T t U μ β A g (Y^10))
    (a : I) (i j : Labels Λ A) :
    |(pulled Λ A (spacetime δ t U μ β a T))⁻¹ i j| * g (position Λ A i) ≤
      2 * Y^163 * g (origin Λ A j) := by
  rw [split_spacetime]
  exact linked_inverse (H := Λ) (fun _ _ hn' => (hn' rfl).elim) hh hd' hi ht hU hβ hn hv
    hμ hd hg hl hq hm i j

end AH.Sweep.Panel
