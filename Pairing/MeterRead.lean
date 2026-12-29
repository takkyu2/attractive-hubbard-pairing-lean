module

public import Pairing.MeterCompare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform access at both ends and the resulting change to every weighted test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "E₀" => boosted t β Y m
local notation "B₁" => crossing t β m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "R₀" => massAt π₁ (exposure A u v)
local notation "R₁" => massAt π₁ (exposure Aᵀ v u)
local notation "Q₀" => (Matrix.map (A⁻¹) abs)
local notation "Q₁" => (Matrix.map (A'⁻¹) abs)
local notation "Q₂" => (Matrix.map (A'⁻¹-A⁻¹) abs)
local notation "W₀" => envelope d b
local notation "P₀" => dialPad f t β m k T
local notation "P₁" => dialPad h t β m k T
local notation "H₀" => (8*E₀)
local notation "H₁" => (8*E₀+E₀)
local notation "tf" => (f = head δ ∨ f = tail δ)
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Gallery.incident (hf : tf) (hh : th) :
    Pad π₁ R₁ B₁ ∧ Controls (R₁ᵀ * Q₀ * R₀) (H₀ • W₀) ∧
    Controls (R₁ᵀ * Q₀ * P₁) (H₀ • W₀) ∧ Controls (P₀ᵀ * Q₀ * R₀) (H₀ • W₀) := by
  obtain ⟨h₁,_,h₂⟩ := Tagged.dominated (X := dialPad (tail δ) t β m k T)
    G.left (G.pad (.inr rfl))
  obtain ⟨h₃,h₄,h₅⟩ := Tagged.dominated (X := dialPad (head δ) t β m k T)
    G.right (G.pad (.inl rfl))
  exact ⟨h₄,G.cross (.inl rfl) (.inr rfl) h₃ h₁ (fun _ _ _ _ he _ => .inl (h₅ _ _ he)),
    G.cross (.inl rfl) hh h₃ (G.pad hh).nn (fun _ _ _ _ he _ => .inl (h₅ _ _ he)),
    G.cross hf (.inr rfl) (G.pad hf).nn h₁ (fun _ _ _ _ _ he => .inr (h₂ _ _ he))⟩

theorem Gallery.read (hf : tf) (hh : th) :
    Controls (P₀ᵀ * Q₂ * P₁) (E₀ • W₀) ∧ Controls (R₁ᵀ * Q₁ * P₁) (H₁ • W₀) := by
  obtain ⟨hb,hy,he,hl,_⟩ := G.pos
  obtain ⟨ht,hc,hr,ha⟩ := G.incident hf hh
  obtain ⟨hs,hs',_⟩ := bank_operating G.hy hl G.spacing
  have hu := rapid_delta G.hb G.hy G.before G.after
  have h₀ := (bank_charge G.hy hl G.spacing).1
  have hw : ∀ i j, W₀ i j > 0 := fun _ _ => rate_pos hb _
  have hm := G.compare.1
  exact ⟨G.cover.all_probes G.old G.new G.regular hm G.major hw ht (G.pad hh)
    h₀ (by positivity) (by positivity) hu G.faces hc hr hs hs' (G.pad hf) he.le ha,
    G.cover.after G.old G.new G.regular hm G.major hw ht (G.pad hh)
    h₀ (by positivity) (by positivity) hu G.faces hc hr hs hs'⟩

end AH.Sweep.Beacon
