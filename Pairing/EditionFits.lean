module

public import Pairing.EditionCoverage
public import Pairing.ExamPair
public import Pairing.ExamWind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembly of a family of physical determinant readings into the path estimates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕊" => Edition.scene D₀ j
local notation "𝕎" => Edition.stencil D₀

local notation "𝕓" => Edition.singleOpen D₀

variable {v₀ : Fin (side n)}
local notation "𝕋" => tick (width X I) v₀
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕞" => Sweep.marked δ t U μ β i₀

open Veil Deck.Layout
variable [Fintype J] {q₀ c₀ a₆ h₉ : ℝ}
local notation "𝕉" => (𝕞 (p true) (p false) (side n) + 𝕞 (p false) (p true) (side n))
local notation "𝕌" => (Stencil.album 𝕎)
local notation "𝕊₀" => (Album.opened 𝕌 true + Album.opened 𝕌 false)
local notation "𝕄" => Album.mass 𝕌

variable [Fintype C] [Fintype E]

def fits (hp : 0 < b) (hr : Measure ρ) (hg : Growth ρ B)
    (ht : ∀ j, (D₀.scene j).L.Ready u v p₁ ρ B k N D b η c
      (tolerance B k N (tighten (tighten ξ))))
    (hx : ∀ j, Prices (D₀.scene j).L (D₀.scene j).ends
      ((D₀.scene j).matrix δ t U μ β i₀) ρ a h₉ y ε)
    (hd : k ≤ a)
    (hm : Socket.Margin (Deck.Layout.budget (Veil.rate B N) (tighten ξ)) h₉ y ε a k) :
    (𝕌).Fits u v p₁ ρ B k N D b η c ξ :=
  (𝕎).fits hp hr hg ht (fun j => (D₀.checked j).distinct) hx hd hm

omit [Fintype C] [Fintype E] in
theorem both (hs : 𝕓) (hc : D₀.central p 𝕋) :
    𝕊₀ ≤ 𝕉 :=
  add_le_add (D₀.open_bound hs hc true) (D₀.open_bound hs hc false)

omit [Fintype C] [Fintype E] in
theorem pair_transfer (hs : 𝕓) (hc : D₀.central p 𝕋) (hb : 0 < b)
    (h : a₆ * 𝕄 ≤ b * 𝕊₀) (hn : 0 ≤ a₆) (hz : q₀ * 𝕫 ≤ 𝕄) :
    a₆*q₀/b * 𝕫 ≤ 𝕉 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_assoc,mul_comm _ b]
  exact ((mul_le_mul_of_nonneg_left hz hn).trans h).trans
    (mul_le_mul_of_nonneg_left (D₀.both hs hc) hb.le)

end Edition

end AH.Fibre.Lane
