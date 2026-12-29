module

public import Pairing.FareChange
public import Pairing.PulseCopy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying the one-row price from the local determinant comparison -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w
local notation "a₀" => M.a i l
local notation "a₁" => M.a' i l
local notation "x₀" => M.x i
local notation "W₀" => M.weight i l
local notation "q₀" => product a₀ a₁ A A' δ x₀

variable [Fintype ι] [Fintype Y]
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}
    {α γ κ κ' : Type} [Fintype α] [Fintype γ] [Fintype κ] [Fintype κ']
    [LinearOrder α] [LinearOrder γ]
    {G : α → Block X I n} {G' : γ → Block X I n} {j₁ : κ → α} {j₂ : κ' → γ}
local notation "Λ" => lines δ t U μ β T
local notation "Λ₂" => lines δ t U μ β T'
local notation "z₁" => Field.cost δ M.ν M.u M.z (M.early f₀) i S
local notation "z₂" => Field.cost δ M.ν M.u' M.z' (M.late f₀) i S
local notation "𝓜" => Photo.Matched δ T T' Λ Λ₂ G G' L
local notation "ℱ" => Photo.film δ T T' G G'
local notation "p₁" => Photo.Estimate δ T T' L ℱ S₁ t U μ β z₁ E₁
local notation "p₂" => Photo.Estimate δ T T' L ℱ S₂ t U μ β z₂ E₂
local notation "Y₀" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y₀ L h
local notation "q₃" => Beacon.quoteCost δ t U μ β T G j₁
local notation "q₄" => Beacon.quoteCost δ t U μ β T' G' j₂
local notation "𝓐" => written (M.a i (ℓ i)) (M.a' i (ℓ i)) A A' δ T S₁ S₂ t β (M.x i) (f₀ i) V

omit [Fintype ι] [Fintype Y] in
theorem moving_price (hv : W₀ v ≠ 0) (hs : Simple δ) (hd : Disjoint S₁ S₂)
    (hw : written a₀ a₁ A A' δ T S₁ S₂ t β x₀ v V) :
    Pulse.Product Λ V (q₀ v) := by
  obtain ⟨_,hz,hz',_⟩ := booked (ticket hv).1
  exact hw.bill hd hs hz hz'

theorem physical_price (hδ : Simple δ) (hr : M.tolls.short)
    (hη : 0 < η) (he : 12*η ≤ 1) (hw : singly w) (hi : i ∉ S)
    (hf : h₁₁) (hg : M.graded η N i (ℓ i) (f₀ i))
    (hm : 𝓜) (ha : p₁) (hb : p₂)
    (hl : Photo.localized δ T T' (S₁ ∪ S₂) P₀) (hp : P₀.card ≤ R) (hd : Disjoint S₁ S₂)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hgap : 𝓖)
    (hV : Pulse.adds G j₁ G' j₂ V) (hv : 𝓐)
    (hq : |l₂ - l₁ - 2*(q₄-q₃)| ≤ E) :
    |l₂ - l₁ - Roll.change W₁ i S| ≤ E + Photo.cost R Y₀ + E₁ + E₂ + N*(12*η) := by
  have hy := M.moving_price (U := U) (μ := μ) (hf.1 i (mem_insert_self ..)) hδ hd hv
  have hz := Pulse.quoted hm ha hb hl hp hd ht hU hβ hμ hgap hV hy hq
  have hz' := M.step_cost hr hη he hw hi hf hg
  rw [abs_le] at hz hz' ⊢
  constructor <;> linarith only [hz,hz']

end Table
end Passage
end AH.Census.Group.Heat.Motion
