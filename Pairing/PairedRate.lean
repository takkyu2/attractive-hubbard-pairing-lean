module

public import Pairing.PanelRate
public import Pairing.LiftedContact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two internal currents have the same integrated boundary measures -/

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
local notation "P₁" => envelope (length (m := m) g) (Y/2)
local notation "H₀" => expense t β Y m

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}
local notation "L₀" => leftAt δ t β k T j (Subtype.val : B → Label m X)
local notation "R₀" => rightAt δ t β k T h (Subtype.val : B → Label m X)
local notation "ℓ" => Flux.left L₀
local notation "ρ" => Flux.right R₀

theorem left_change {α γ ε : Type} [Fintype α] [Fintype γ]
    {f u : α → ε} {f' u' : γ → ε} {P Q : SqR ε} {d : ε → ℝ}
    (hf : Cover P Q f u f' u' d) (w : ε) :
    exposure P f u w = exposure Q f' u' w := by
  rw [exposure,exposure]
  by_cases hh : w ∈ Set.range f
  · rw [ite_eq_left hh,ite_eq_left (hf.rs ▸ hh)]
  rw [ite_eq_right hh,ite_eq_right (show w ∉ Set.range f' by rw [← hf.rs]; exact hh)]
  simp only [hf.rows _ hh]
  exact same_sum (f := fun y => |Q w y|) hf.ci hf.ci' hf.cs

theorem sum_tag {α γ ε ι : Type} [Fintype α] [Fintype γ]
    {f u : α → ε} {P : SqR ε} {d : ε → ι} {e : γ → ι} {p : γ → ε → ℝ}
    (h : Tagged P f u d e p) (hn : ∀ a i, 0 ≤ p a i) (w : ε) :
    exposure P f u w ≤ ∑ x, p x w := by
  by_cases hh : exposure P f u w = 0
  · rw [hh]
    exact sum_nonneg fun _ _ => hn _ _
  obtain ⟨x,_,hx⟩ := h w hh
  exact hx.trans (single_le_sum (f := fun x => p x w) (fun _ _ => hn _ _) (mem_univ x))

local notation "K₀" => Flux.change M₀ M₂ r₁ c₁ r₂ c₂ j h
local notation "K₁" => Flux.changeRate M₀ D₁ M₂ D₂ r₁ c₁ r₂ c₂ j h

include he hk

set_option maxHeartbeats 800000 in
theorem contact_rate (hd : Simple δ) (hY : 2 ≤ Y)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hh : Tiled (finePins I T) Λ A)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hf : Cover M₀ M₂ r₁ c₁ r₂ c₂ χ)
    (ev : Chart r₁ j) (ew : Chart c₁ h) (ev' : Chart r₂ j) (ew' : Chart c₂ h)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    {p : ℝ} (hv : Patch.volume (pulled Λ A Λ) ≤ p)
    (hv' : Patch.volume (pulled Λ₂ A' Λ₂) ≤ p) (z : X) :
    (Γ).Pays (Prod.snd ∘ h) ((Γ).atCut z (Prod.snd ∘ j) (Prod.snd ∘ h) K₀ K₁)
      (veil ℓ ρ (2*internalRate l Y p)) z := by
  obtain ⟨hl,hr⟩ := surface_tags he hk hh ht hβ hμ hb
  have h₁ (x : κ) : exposure M₀ r₁ c₁ (j x) ≤ (ℓ) x :=
    sum_tag hl (fun _ => (edgeMeasure_contact ht hβ _ _).nn) _
  have h₂ (x : κ) : exposure (M₀)ᵀ c₁ r₁ (h x) ≤ (ρ) x :=
    sum_tag hr (fun _ => (edgeMeasure_contact ht hβ _ _).nn) _
  have h₁' (x : κ) := h₁ x
  have h₂' (x : κ) := h₂ x
  have hu := load_rate (j := j) (h := h) (u := ℓ) (w := ρ) g hd hY ha hg hv
    (fun x => by specialize h₁ x; rw [exposure,ite_eq_right (ev.away x)] at h₁; exact h₁)
    (fun x => by specialize h₂ x; rw [exposure,ite_eq_right (ew.away x)] at h₂; exact h₂) z
  have hu' := load_rate (j := j) (h := h) (u := ℓ) (w := ρ) g hd hY ha' hg' hv'
    (fun x => by
      specialize h₁' x
      rw [left_change hf,exposure,ite_eq_right (ev'.away x)] at h₁'
      exact h₁')
    (fun x => by
      specialize h₂' x
      rw [hf.exposure_eq,exposure,ite_eq_right (ew'.away x)] at h₂'
      exact h₂') z
  rw [Flux.Gauge.atCut,Flux.change,Flux.changeRate,Flux.shift_sub]
  refine (hu.sub hu').mono fun x y => le_of_eq ?_
  simp only [Matrix.add_apply,veil,Matrix.of_apply]
  ring

end AH.Sweep.Beacon
