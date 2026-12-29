module

public import Pairing.CurrentSurface
public import Pairing.CapDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Comparing the current seen on the common exterior to the two internal currents -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

local notation "Γ" => spatial g i
local notation "D₁" => tangent δ i M₀
local notation "D₂" => tangent δ i M₂
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "Q₁" => Flux.Gauge.lift Γ Prod.snd Prod.snd
local notation "P₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}
local notation "L₀" => leftAt δ t β k T j (Subtype.val : B → Label m X)
local notation "R₀" => rightAt δ t β k T h (Subtype.val : B → Label m X)

local notation "ℓ" => Flux.left L₀
local notation "ρ" => Flux.right R₀
local notation "K₀" => Flux.change M₀ M₂ r₁ c₁ r₂ c₂ j h
local notation "K₁" => Flux.changeRate M₀ D₁ M₂ D₂ r₁ c₁ r₂ c₂ j h
local notation "Q₂" => (Q₀ * ((14*(side l:ℝ)) • Matrix.map Λ abs) * Q₀)
local notation "a₀" => (β*t/(side m:ℝ))
local notation "σ₀" => allowance t β Y m a

variable {D p : ℝ}
local notation "C₀" => accessCost X a₀ A₉ D
local notation "C₁" => visitPrice l C₀ A₉
local notation "C₂" => (σ₀+2*internalRate l Y p)
local notation "C₃" => Flux.tripleCost (C₂*((Finset.card B:ℝ)^2*C₁))

theorem triple_mono {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) :
    Flux.tripleCost p ≤ Flux.tripleCost q := by
  unfold Flux.tripleCost
  have hq := hp.trans h
  gcongr

include he hk

set_option maxHeartbeats 1200000 in
theorem compare_currents
    (hI : Fintype.card I ≤ 3) (hd : Simple δ) (ht : 0 < t) (hβ : 0 < β)
    (hμ : |μ+U/2| ≤ t) (hy : 1024 ≤ Y)
    (hD : 1 ≤ D) (hw : 1 ≤ a₀)
    (hb₇ : 8 ≤ b) (hle : b ≤ Y)
    (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (hobs : ∀ z ∈ B, valid₀ z)
    (hsp : ∀ z ∈ B, Spaced k D z.1 T)
    (hM : (M₂).det ≠ 0)
    (hh : Tiled (finePins I T) Λ A)
    (hf : Cover M₀ M₂ r₁ c₁ r₂ c₂ χ)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    (hp : Patch.volume (pulled Λ A Λ) ≤ p)
    (hp' : Patch.volume (pulled Λ₂ A' Λ₂) ≤ p)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hs : 2*(σ₀*A₉*131072^2) ≤ 1)
    (ev : Chart r₁ j) (ew : Chart c₁ h)
    (hK : Controls K₀ (coat L₀ (Matrix.submatrix P₀ Subtype.val Subtype.val) R₀ σ₀)) :
    |Flux.observe M₂ D₂ - Flux.observe M₀ D₁ -
      (Flux.observe (pulled Λ₂ A' M₂) (pulled Λ₂ A' D₂) -
       Flux.observe (pulled Λ A M₀) (pulled Λ A D₁))| * saving l ≤ C₃ := by
  obtain ⟨d,hh₁,hd'⟩ := same_chart ev.inside hf.ri' hf.rs
  obtain ⟨w,hh₂,hw'⟩ := same_chart ew.inside hf.ci' hf.cs
  have ev' : Chart r₂ j := ⟨d,hh₁,fun i => (hd' i).trans (ev.outer i)⟩
  have ew' : Chart c₂ h := ⟨w,hh₂,fun i => (hw' i).trans (ew.outer i)⟩
  have hY : 0 < Y := by linarith
  have hmp : 0 < (side m:ℝ) := by unfold side; positivity
  have h₁ : 0 ≤ σ₀ := by unfold allowance leak defectLimit; positivity
  have hp₀ : 0 ≤ p := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hp
  have h₂ : 0 ≤ 2 * internalRate l Y p := by unfold internalRate Flux.Gauge.toll; positivity
  have h₃ := hf.equal ev h
  have h₄ : (D₁).submatrix j h = (D₂).submatrix j h :=
    congrArg (currentMatrix δ i (Prod.snd ∘ j) (Prod.snd ∘ h)) h₃
  have hb₁ : 0 < b := by linarith
  have hm : 1 ≤ b/2 := by linarith
  have hx := (torus_profile g (m := m) hI hm).part
    (s := (Subtype.val : B → Label m X)) Subtype.val_injective
  have hx' (x y : B) : P₁ x.val y.val ≤ 1 :=
    (rate_upper (zero_lt_one.trans_le hm) _).trans
      ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hm)).trans_eq one_div_one)
  have ht' := hv.travel_access g (e := (Subtype.val : B → Label m X)) ht hβ hb₁ ev.inj ew.inj
    (fun x => hobs x x.property)
  have hl : ∀ u, 0 ≤ ℓ u := fun u => sum_nonneg fun _ _ => ht'.left.pos _ _
  have hr : ∀ u, 0 ≤ ρ u := fun u => sum_nonneg fun _ _ => ht'.right.pos _ _
  have hc (z : X) : (Γ).Pays (Prod.snd ∘ h)
      ((Γ).atCut z (Prod.snd ∘ j) (Prod.snd ∘ h) K₀ K₁) (veil ℓ ρ C₂) z :=
    Flux.Gauge.widen (contact_rate g he hk hd (by linarith) ht hβ hμ hh hb hf
      ev ew ev' ew' ha ha' hg hg' hp hp' z) h₂ hl hr (le_add_of_nonneg_left h₁)
        (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨hn,hb'⟩ := visit_surface g he hk hI ht hβ hμ hb₇ hD hw hv hobs hsp ev.inj ew.inj
  have hK' : Controls K₀ (coat L₀
      (Matrix.submatrix (envelope (length g) b) Subtype.val Subtype.val) R₀ σ₀) := by
    refine hK.mono fun u v => ?_
    simp only [coat,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.submatrix_apply]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (rate_weaken hb₁ hle _) (ht'.left.pos _ _))
        (ht'.right.pos _ _)) h₁
  refine (Flux.external_current ev ew ev' ew' hv.1 hM ha ha' h₃ h₄ hx hx' ht' h₁
    (le_add_of_nonneg_right h₂) hs (lifted_coat g ht hβ hb₁ h₁ hK')
    ((Γ).lift_nn Prod.snd Prod.snd (M₀)⁻¹) (visit_nn g) hc
    (visit_pays g hd hv.1)).trans ?_
  exact triple_mono (mul_nonneg (add_nonneg h₁ h₂) hn)
    (mul_le_mul_of_nonneg_left hb' (add_nonneg h₁ h₂))

end AH.Sweep.Beacon
