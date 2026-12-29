module

public import Pairing.StationPrice
public import Pairing.TraceStep
import Mathlib.Tactic.Linarith

/-! # A cut bound with the same discrete jump-time law on either side of the map -/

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

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable {ρ : Type} [Fintype ρ] {q : ρ → Leap B J} {w : Tickets D q}
local notation "Π₁" => likelihood e S D T q t β h
local notation "A₁" => leapMass D q τ₀
variable {θ : ρ → ι} {f : ρ → Deck e I F c S D T L}
local notation "γ" => curve e I D q w θ x
local notation "M₀" => spacetime δ t U μ β i T
local notation "χ" => (fence (n := n) (I := I) Z k')
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m' k')
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜
local notation "T₃" => toggle (swept u₁ w₁ γ) T

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

set_option maxHeartbeats 1200000 in
theorem Prepared.ticket_price
    (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hI : 1 ≤ Fintype.card I)
    (hη : 0 < η) (he : η ≤ 1/2) (hw : Group.width F M) (hd : Simple δ)
    (hf : Fine D₀ η Y) (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hp : fills S D) (hs : ∀ i, Straight (D i)) (hH : 0 ≤ H) (hS : Δ ≤ H)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*H)
    (hR : 0 ≤ R) (hm : Δ ≤ ((a₂.val:ℝ)-a₁.val-L)*b₀ + R)
    (hi : d₀ ≤ 3) (he₁ : side n = side m' * k') (hk : 0 < k')
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b') (hyb : b'^(Z₁+8) ≤ Y)
    (hw₀ : 1 ≤ τ₀/(side m':ℝ)) (he₀ : τ₀/(side m':ℝ) ≤ Y) (hd₀ : 300 ≤ a)
    (hdeep : deep δ T r₁ c₁ L a χ)
    (hb : perimeter m' k' M₀ r₁ c₁ ⊆ Z') (hB : Z'.Nonempty)
    (hobs : ∀ z ∈ Z', ¬hidden G (shadow G t U μ β Y i m' k' T) z)
    (hpos : ∀ T' : Record X (side n), 0 ≤ Records.mass U β T')
    (rp : JumpRoster e I F c S D T L E₁ q w f) (o : assigned v f θ)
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
      ((1+6*η)^K * A₁ * Π₁ w) *
      Real.exp ((ν-2*d₀)*k₀*Δ +
        walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))) *
      forced δ t U μ β i f₀ f₁ T₃ := by
  have ha : Scan e δ F c S D T K L h := ⟨hd,hp.1,g.clean.read⟩
  have hu := g.station_price ht hU hβ hn hv hμ hI hη he hw hd hf hg hp hs hH hS hl hc hR hm hi
    he₁ hk hy hbb hyb hw₀ he₀ hd₀ hdeep hb hB hobs hpos (rp.follows_all ha p₁ o h₁) rL rR h₀
    hz₁ hz₂ p₁ hw₁ h₁ h₂ hW hx hz hD
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ (forced_nn (hpos _))
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact rp.price g hd hp.1 ht hβ hU hη (by linarith only [he]) hg

end AH.Census.Group
