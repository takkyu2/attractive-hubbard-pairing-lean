module

public import Pairing.TimeBasis
public import Pairing.TimeVisits
import Mathlib.Tactic.Linarith

/-! # The price of one inspected program, also for a partial interval -/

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

variable [Fintype B] {A : Finset B} {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (partTime D A τ₀)
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "w₁" => (t₀ a₂)

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}
local notation "Q₁" => replay e δ D x s
local notation "γ" => curve e I D Q₁ w (crew s) x

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

variable {R₀ : ℝ} {V : Finset X} {o : Program ι I D}
local notation "𝒞" => partCharge e δ S D A t U β h x
local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "𝒳" => sweptProgram e δ D a₁ a₂ x
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')

variable (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

set_option maxHeartbeats 1600000 in
theorem Survey.issue (ha : 𝒜₁ o T) :
    Collection.issued δ t U μ β H i T G M K L a k' Z₁ S Z Z' V f₀ f₁ (𝒳 o) (κ₁ * 𝒞 o T) := by
  obtain ⟨⟨g,hd,hb,hB,hobs,rL,rR,h₀,hz₁,hz₂,hx,hz,hD⟩,hW,m,v,f,rp,ho,_,p₁,hw₁,h₁,h₂⟩ := ha
  have ha₁ : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,g.clean.read⟩
  have hh : Tiled (finePins I T) Λ 𝒜 := ha₁.tiled
  have hγ := rp.follows_all ha₁ p₁ ho h₁
  obtain ⟨cu,hsize,hf',hf''⟩ := ha₁.terminals z.band.straight rL rR h₀ hz₁ hz₂ p₁ hw₁ h₁ h₂
  have hy' : 48*degree d₀ ≤ Y := by
    have hd' : (d₀:ℝ) ≤ 3 := by exact_mod_cast z.hi
    unfold degree
    linarith only [hd',z.hy]
  have hreg := ha₁.regular z.ht z.hU z.hβ z.hg g.loss z.hη z.he
    (small_parameters z.ht z.hU (dilate_spec z.ht z.hU) z.hn z.hv hy').2.1 (μ := μ)
  have hη' : η ≤ 1 := by linarith only [z.he]
  have hT := loss_count z.hg g.loss hη'
  refine ⟨hT,_,inferInstance,𝒜,Paths.used v,Paths.start v,Paths.finish v,
    ⟨hh,hd,hb,hB,hobs,ha₁.isolated,ha₁.volume z.hw,ha₁.tile_size,ha₁.move_count,hreg,
    p₁.strands hh,fun _ hw => hW _ (p₁.on_curve hγ hw₁ hw),cu,hsize,hf',hf'',hx,hz,hD⟩,
    display_inside he,fun _ _ hp => p₁.recover hγ hw₁ hh hp,?_⟩
  have hA := visitedBy_range ha₁ z.band rL rR p₁ hw₁ cov ha₀
  have hcost := g.part_drift z.ht z.hU z.hβ z.hn z.hv z.hμ z.hI z.hη z.he z.hw z.hd
    z.hf hy' z.hg z.band.fill z.band.straight z.hH z.hS z.hl z.hc p₁ (fun j => (hw₁ j).2.le) hA
    hR (section_part_time hT z.positive_time hm)
  have hs := rp.support p₁ hw₁ cov
  rw [← part_charge_eq hs o.2]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (rp.price g z.hd z.band.fill.1 z.ht z.hβ z.hU z.hη hη' z.hg)
      (Real.exp_pos _).le)
  unfold walkError
  rw [← add_assoc _ (deletionError ..)]
  exact add_le_add_left hcost _

end AH.Census.Group
