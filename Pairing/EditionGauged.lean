module

public import Pairing.EditionSecured
public import Pairing.SceneGauge
public import Pairing.EditionKept

/-! # Select the occupied classes together with their winding coordinates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
local notation "𝒯" => Record X (side n)
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}
local notation "𝑲" => (Edition.keys P key)
local notation "𝑱" => (↥𝑲)

open Veil Deck.Layout
variable [Fintype Ω] [Fintype C] [Fintype E]
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ ρ' : C → C → ℕ}
    {b y c h₀ h₁ ε H ξ : ℝ} {N N' k₀ a : ℕ} {τ : Stamp (side n) (width X I)}
    {Z₀ : Record X (side n) × Ω → Finset C}
    {R : Type} {l : ℕ} [NeZero l] [Fintype R] [DecidableEq R] {σ : Ω → R → Fin l}
    {V : Veil.Gate.Draws l R (Record X (side n)) → Finset C}
local notation "𝓜" => spacetime δ t U μ β i₀
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕏" => Beacon.samples δ t U μ β i₀ (side n)
local notation "𝕮" => (0 < Cubic.Mass.total 𝕏)
local notation "𝕗" => (tighten (tighten ξ))
local notation "𝕢" => (tolerance 3 k₀ N 𝕗)
local notation "𝕧" => (Deck.Layout.budget (Veil.rate 3 N) (tighten ξ))
local notation "𝕨" => (Socket.Margin 𝕧 h₀ h₁ ε a k₀)
local notation "𝕥" => (tighten (𝕗/2))
local notation "𝕑" => (fun x T => Z₀ (T,x))
local notation "𝕐" => (fun x T => V (T,σ x))
local notation "𝕘" => (fun x T s => Scene.Funded s δ t U μ β i₀ p τ T u v p₁ ρ k₀ N N' a h₀ h₁ ε b y c 𝕢 H (𝕑 x) (𝕐 x))
local notation "𝕬" => (Edition C 𝑱 Ω δ n t U μ β i₀)
namespace Edition

variable {L : ℕ} {base : C → ℤ} {jump : E → ℤ} {θ : ℝ} {bad : Record X (side n) → Prop}
local notation "𝖌" => (fun s => Nonempty (Scene.Gauge s δ t U μ β i₀ u v L base jump θ))
local notation "𝖇" => (fun x T s => 𝕘 x T s ∧ 𝖌 s)

theorem gauge_collect (hM : ∀ T : 𝒯, 0 ≤ Records.mass U β T)
    (hz : 𝕮) (hb : 0 < b) (hm : Measure ρ) (hg : Growth ρ 3)
    (hd : k₀ ≤ a) (hε : 𝕨) (hp : 0 ≤ 𝕗) (hq : 𝕗/2 ≤ 1/8)
    (ht : fairTable α σ)
    (hl : Rare (mixLaw α ((𝕏).law hz)) ρ' Z₀ 𝕥)
    (hr : Rare (Gate.choose ((𝕏).law hz) l R) ρ' V 𝕥)
    (h₀' : p₁ true = p₁ false) (hc : (𝕏).law hz (fun T => bit (bad T)) ≤ 1/4)
    (hk : ∀ x T, ¬bad T → (𝓜 T).det ≠ 0 → (∀ u, p₁ u ∉ 𝕑 x T) → (∀ u, p₁ u ∉ 𝕐 x T) → P x T)
    (he : ∀ x T, P x T → ∃ s : Scene C X I n,
      s.Classifies (key x) (key x none T) ∧ 𝖇 x T s) :
    ∃ D₀ : 𝕬, D₀.Secured u v p τ p₁ ρ ρ' k₀ N N' b y c H ξ ∧
      ∃ S : D₀.stencil.album.Lifts u v L jump, S.error (D₀.turns L) (2*(θ/L)) := by
  have ha₀ (x T) (h : P x T) : ∃ s : Scene C X I n, s.Verified δ t U μ β i₀ ∧
      s.Classifies (key x) (key x none T) ∧ 𝖇 x T s := by
    obtain ⟨s,hs,hf⟩ := he x T h
    exact ⟨s,hf.1.screened.verified,hs,hf⟩
  obtain ⟨D₀,hs,ha,hj⟩ := choose_sorted α hM 𝖇 ha₀
  choose T _ _ hf using hj
  have hs₀ (b : Bool) : p₁ b = p₁ false := by cases b <;> [rfl; exact h₀']
  have hh := D₀.kept_half (x₀ := p₁ false) hs.closed ha hz (div_nonneg hp zero_le_two) hq
    (hl.union (hr.withTable ht) (div_nonneg hp zero_le_two))
    hc (fun x T hT hx hg' => hs.retained (hk x T hg' hT
      (fun i h => hx (mem_union_left _ (by rwa [← hs₀ i])))
      (fun i h => hx (mem_union_right _ (by rwa [← hs₀ i])))))
  have hz' : 0 < 𝕫 := by rw [← D₀.samples_eq]; exact hz
  let S := fun j => Classical.choice (hf j).2
  refine ⟨D₀,?_,lifts S,read_lifts S⟩
  refine ⟨hs.closed,hs.opened,fun j => (hf j).1.screened.central,(half_pos hz').trans_le hh,
    hh,⟨D₀.fits hb hm hg (fun j => (hf j).1.ready) (fun j => (hf j).1.screened.prices) hd hε⟩,?_⟩
  exact D₀.certify hs.closed ha hz hh hp ht hl hr fun j => (hf j).1.supplied

end Edition

end AH.Fibre.Lane
