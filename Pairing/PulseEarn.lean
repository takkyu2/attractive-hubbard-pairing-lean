module

public import Pairing.PulseResult
public import Pairing.PulseFare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Substitution of the physical inventory into the one-name cost -/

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

variable [Fintype ι] [Fintype Y]
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}
    {κ κ' : Type} [Fintype κ] [Fintype κ']

variable {G₀ : Finset (Strip X I (side n))} {a b : κ → Strip X I (side n)}
    {a' b' : κ' → Strip X I (side n)} {pool : Finset (Block X I n)}
    {parts : ι → Finset (Block X I n)} {V₁ V₂ : Finset (Block X I n)}
local notation "G" => Pulse.array T G₀ V₁ a b
local notation "G'" => Pulse.array T' G₀ V₂ a' b'
local notation "j₁" => Pulse.forced (κ := κ) T G₀ V₁
local notation "j₂" => Pulse.forced (κ := κ') T' G₀ V₂
local notation "m₁" => Pulse.massCost δ t U μ β T G V₁
local notation "m₂" => Pulse.massCost δ t U μ β T' G' V₂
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
local notation "𝓐" => written (M.a i (ℓ i)) (M.a' i (ℓ i)) A A' δ T S₁ S₂ t β (M.x i) (f₀ i) V

set_option maxHeartbeats 1200000 in
theorem recorded_price (hδ : Simple δ) (hr : M.tolls.short)
    (hη : 0 < η) (he : 12*η ≤ 1) (hw : singly w) (hi : i ∉ S)
    (hf : h₁₁) (hg : M.graded η N i (ℓ i) (f₀ i))
    (hm : 𝓜) (ha : p₁) (hb : p₂)
    (hl : Photo.localized δ T T' (S₁ ∪ S₂) P₀) (hp : P₀.card ≤ R) (hd : Disjoint S₁ S₂)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hgap : 𝓖)
    (ha₀ : Pulse.Assembly T G₀ V₁ a b) (hb₀ : Pulse.Assembly T' G₀ V₂ a' b')
    (hv₁ : V₁ = Pulse.joinMoves pool parts S) (hv₂ : V₂ = Pulse.joinMoves pool parts (insert i S))
    (hk : Pulse.separate pool parts (insert i S)) (hv : 𝓐) (hs : parts i = V)
    (hq : |l₂ - l₁ - (m₂-m₁)| ≤ E) :
    |l₂ - l₁ - Roll.change W₁ i S| ≤ E + Photo.cost R Y₀ + E₁ + E₂ + N*(12*η) := by
  let _ : LinearOrder (Pulse.Part T G₀ V₁ κ) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (Pulse.Part T' G₀ V₂ κ') :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hV : Pulse.adds G j₁ G' j₂ V := hs ▸
    Pulse.one_more hi hk (ha₀.recover.trans hv₁) (hb₀.recover.trans hv₂)
  rw [← Pulse.slope hm.left hm.right ha₀.recover hb₀.recover] at hq
  exact M.physical_price hδ hr hη he hw hi hf hg hm ha hb hl hp hd ht hU hβ hμ hgap hV hv hq

end Table
end Passage
end AH.Census.Group.Heat.Motion
