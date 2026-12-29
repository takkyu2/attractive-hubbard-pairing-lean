module

public import Pairing.TicketPrice
public import Pairing.ProgramLaw

/-! # Pointwise electron charge of a labelled program of walks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (duration S τ₀)
local notation "l₀" => Paths.start v
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}
local notation "Q₁" => replay e δ D x s
local notation "γ" => curve e I D Q₁ w (crew s) x
local notation "M₀" => spacetime δ t U μ β i T
local notation "χ" => (fence (n := n) (I := I) Z k')
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m' k')
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜
local notation "T₃" => toggle (swept u₁ w₁ γ) T

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

local notation "𝒞" => walkCharge e δ S D t U β h x
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

structure Survey
    (e : J ↪ X) (δ : I → X) (F : J → C) (S : Finset (Coord n)) (D : B → Bin n)
    (t U μ β ν η : ℝ) (K M L h : ℕ) (H D₀ R : ℝ) (a₁ a₂ : Fin (side n))
    (m' k' a Z₁ : ℕ) (b' : ℝ) : Prop where
  ht : 0 < t
  hU : 0 < U
  hβ : 0 < β
  hn : 0 ≤ ν
  hv : ν ≤ 1
  hμ : μ = chem (Fintype.card I) t U ν
  hI : 1 ≤ Fintype.card I
  hη : 0 < η
  he : η ≤ 1/2
  hw : Group.width F M
  hd : Simple δ
  hf : Fine D₀ η (dilate t U)
  hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h
  band : Ribbon S D L
  hH : 0 ≤ H
  hS : duration S (β*scale t U) ≤ H
  hl : ∀ i, D₀ ≤ duration (D i).indices (β*scale t U)
  hc : ∀ i, (2:ℝ)^K * duration (D i).indices (β*scale t U) ≤ 2*H
  hR : 0 ≤ R
  hm : duration S (β*scale t U) ≤
    ((a₂.val:ℝ)-a₁.val-L)*(dt (side n)*(β*scale t U)) + R
  hi : Fintype.card I ≤ 3
  he₁ : side n = side m' * k'
  hk : 0 < k'
  hy : 1024 ≤ dilate t U
  hbb : 256 ≤ b'
  hyb : b'^(Z₁+8) ≤ dilate t U
  hw₀ : 1 ≤ (β*scale t U)/(side m':ℝ)
  he₀ : (β*scale t U)/(side m':ℝ) ≤ dilate t U
  hd₀ : 300 ≤ a
  hpos : ∀ T' : Record X (side n), 0 ≤ Records.mass U β T'

set_option maxHeartbeats 1200000 in
theorem Survey.program_price
    (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (g : Prepared e δ F c S D T K L h t U β η)
    (hdeep : deep δ T r₁ c₁ L a χ)
    (hb : perimeter m' k' M₀ r₁ c₁ ⊆ Z') (hB : Z'.Nonempty)
    (hobs : ∀ z ∈ Z', ¬hidden G (shadow G t U μ β Y i m' k' T) z)
    (rp : JumpRoster e I F c S D T L E₁ Q₁ w f) (o : assigned v f (crew s))
    (rL : Station e F c S D T L α₁ a₁) (rR : Station e F c S D T L α₂ a₂)
    (h₀ : α₁ ≠ α₂) (hz₁ : ∀ j, spare T a₁ (z₁ j)) (hz₂ : ∀ j, spare T a₂ (z₂ j))
    (p₁ : Paths 𝒜 u₁ m v)
    (hw₁ : ∀ j, (𝒜 (r₀ j)).enters.1 ≤ w₁ ∧ w₁ < (𝒜 (r₀ j)).leaves.1)
    (h₁ : ∀ j, (𝒜 (l₀ j)).enters.2 = x j)
    (h₂ : ∀ j, (𝒜 (r₀ j)).leaves.2 = y j)
    (hW : ∀ z, swept u₁ w₁ γ z → χ z = 0)
    (hx : ∀ j, χ (f₀ j) = 0) (hz : ∀ j, χ (f₁ j) = 0)
    (hD : ∀ j, length G (π₀ (f₀ j)) (π₀ (f₁ j)) ≤ Z₁) :
    original δ t U μ β i T ≤
      (κ₁ * 𝒞 ⟨s,w⟩ T) * forced δ t U μ β i f₀ f₁ T₃ := by
  have hu := g.ticket_price z.ht z.hU z.hβ z.hn z.hv z.hμ z.hI z.hη z.he z.hw z.hd z.hf z.hg
    z.band.fill z.band.straight z.hH z.hS z.hl z.hc z.hR z.hm z.hi z.he₁ z.hk z.hy z.hbb z.hyb
    z.hw₀ z.he₀ z.hd₀ hdeep hb hB hobs z.hpos rp o rL rR h₀ hz₁ hz₂ p₁ hw₁ h₁ h₂ hW hx hz hD
  rw [← charge_eq z.band.fill w]
  exact hu

end AH.Census.Group
