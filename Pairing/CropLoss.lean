module

public import Pairing.CropBudget

/-! # Reduction of lost seed events to simultaneous paid tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : Unit → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V : Finset X} {A : Finset B} {R₀ q r C₀ : ℝ} {b d : B}
    {σ θ γ : ℝ} {x y : Unit → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {o : Unit → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b') (he : ∀ j, F j = c → e j ∈ V)

open Collection
variable {P : Finset (B × B)} {s l z' : ↥P → Fin (side n)} {α ω : ↥P → B}
    {θ' : ↥P → ℝ} {W₁ W₂ : ↥P → Finset (Label m' X)} {U₀ : ↥P → Finset B}
local notation "𝓡" => tripSeen e I F c S D L Y₃
local notation "Ω₀" => (fun j : ↥P =>
    Ready e δ F c S D t U μ β η K L h i G (α j) (ω j) (s j) (l j) (z' j) k' a (W₁ j) (W₂ j))
include z he

set_option maxHeartbeats 650000 in
theorem Survey.loss_cover
    (hn : Y₁ ⊆ Y₂) (hn' : Y₂ ⊆ Y₃) (hy : Y₃ ⊆ V)
    (hstep : ∀ x ∈ Y₂, ∀ y, mileage G (y-x) ≤ 1 → y ∈ Y₃)
    (hr : 1 < r) (hfar : ∀ x ∈ Y₁, ∀ y ∉ Y₂, r ≤ mileage G (y-x))
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ j, Sight G Y₃ (s j) (l j) (z' j) (θ' j) (W₁ j) k' Z₁)
    (hh : ∀ j, (D (α j)).stop = (D j.val.1).first ∧ (D j.val.2).stop = (D (ω j)).first)
    (hb : ∀ j : ↥P, j.val.1 ≠ j.val.2)
    (hu : ∀ m, 2*(Fintype.card I:ℝ)*v₀ m ≤ 1)
    (cov : ∀ j, coversTime D (U₀ j) (s j) (l j))
    (hR : 0 ≤ R) (hm : ∀ j, partTime D (U₀ j) τ₀ ≤
      (((l j).val:ℝ)-(s j).val-L)*(dt (side n)*τ₀)+R)
    (hc : ∀ j, ((1+6*η)^K * Real.exp (ν*partTime D (U₀ j) τ₀ +
      walkError (Fintype.card I) 1 M K (W₂ j).card H η R (L*(dt (side n)*τ₀)) Y
        (dt (side n)*(β*U/2)))) * (Heat.price I H q * Real.exp (-(q*r))) ≤ C₀)
    (h₀ : ∀ T ∈ E, Scan e δ F c S D T K L h)
    (h₁ : ∀ T ∈ E, ∀ b ∈ moving F c D (projected e S T),
      ∀ d ∈ moving F c D (projected e S T), (D b).stop ≤ (D d).first →
        a₁.val < (D b).stop → (D d).first ≤ a₂.val → (b,d) ∈ P)
    (h₂ : ∀ T ∈ E, ∀ j, Ω₀ j T)
    (hf : ∀ T ∈ E, roaming e I F c S D L a₁ a₂ Y₁ Y₂ T) :
    FlightCover δ t U μ β H i G M K L a k' Z₁ m' S V D P C₀ E := by
  refine ⟨s,l,W₁,W₂,(fun j x y T => Ω₀ j T ∧ r ≤ mileage G (y-x) ∧ 𝓡 j.val.1 j.val.2 x y T),?_,?_,?_⟩
  · intro j
    have ha := (hs j).left.trans_le (hs j).right
    have := (hs j).slack
    constructor <;> omega
  · intro j
    have ha := (hs j).left.le.trans (hs j).right
    exact (z.retime ha).flight he (cov j) ha hR (hm j) (hs j)
      (hh j).1 (hh j).2 hq hq' (hb j) hu (hc j)
  intro T hT
  obtain ⟨b,d,_,hle,hb₁,hd₁,u,hux,v,hvy,hf',ht⟩ := (h₀ T hT).lost z.band hn' hstep hr hn
    hfar (hf T hT)
  obtain ⟨a,k,ha,hk,_⟩ := id ht
  have hp := h₁ T hT b (mem_filter.mpr ⟨mem_univ _,ha.moves⟩) d
    (mem_filter.mpr ⟨mem_univ _,hk.moves⟩) hle hb₁ hd₁
  exact ⟨⟨(b,d),hp⟩,u,hy hux,v,hy hvy,h₂ T hT _,hf',ht⟩

end AH.Census.Group
