module

public import Pairing.CropGuard
public import Pairing.RideExtract

/-! # An exit at any time gives two distinct bins carrying a long directed segment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {b₁ b₂ α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)}
  {i₁ i₂ : Deck e I F c S D T L} {l' : ℕ} {G : Spectral.Grid δ (side l')}
  {Y₁ Y₂ Y₃ : Finset X} {x y : X} {r : ℝ}
local notation "t₀" => (pinSlot X I)
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)
local notation "τ₁" => (t₀ z₀)

def tripSeen (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (L : ℕ) (Y : Finset X) (b d : B) (x y : X) (T : Record X (side n)) :=
  let A := display e I F c S D T L
  ∃ i j, taggedAt e I F c S D T L b i ∧ taggedAt e I F c S D T L d j ∧
    Ride A i j ∧ withinSites A Y i j ∧ (A i).enters.2 = x ∧ (A j).leaves.2 = y

local notation "𝓡" => tripSeen e I F c S D L Y₃

def roaming (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (L : ℕ) (a₁ a₂ : Fin (side n))
    (Y₁ Y₂ : Finset X) (T : Record X (side n)) :=
  let A := display e I F c S D T L
  let u := pinSlot X I a₁
  let w := pinSlot X I a₂
  ∃ j, during A u w j ∧ (A j).enters.2 ∈ Y₁ ∧ (A j).leaves.2 ∈ Y₁ ∧
    ¬enclosed A u w Y₂ j

local notation "𝒲" => roaming e I F c S D L a₁ a₂ Y₁ Y₂ T

omit [Fintype B] in
theorem roaming_of_seed (hx : x ∈ Y₁) (hv : a₁ ≤ z₀) (hv' : z₀ ≤ a₂)
    (ho : onSpan Φ₀ τ₁ x) (hl : ¬confined e I F c S D L a₁ a₂ z₀ Y₂ x T) : 𝒲 := by
  have h : ¬∀ j, seedAt 𝒜 τ₁ x j → enclosed 𝒜 u₁ w₁ Y₂ j := fun he => hl ⟨ho,he⟩
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hi := hj.2.2
  have hh : (𝒜 j).leaves.2 = x := by
    obtain ⟨s,he⟩ := hj.2.1
    rw [he] at hi ⊢
    exact hi
  exact ⟨j,⟨hj.1.1.trans ((pins_strict X I).monotone hv'),
    ((pins_strict X I).monotone hv).trans_lt hj.1.2⟩,hi.symm ▸ hx,hh.symm ▸ hx,hj'⟩

theorem Scan.lost (g : Scan e δ F c S D T K L h) (r₀ : Ribbon S D L)
    (hsub : Y₂ ⊆ Y₃) (hstep : ∀ x ∈ Y₂, ∀ y, Heat.mileage G (y-x) ≤ 1 → y ∈ Y₃)
    (hr : 1 < r) (hx : Y₁ ⊆ Y₂) (hfar : ∀ x ∈ Y₁, ∀ y ∉ Y₂, r ≤ Heat.mileage G (y-x))
    (hl : 𝒲) :
    ∃ b d, b ≠ d ∧ (D b).stop ≤ (D d).first ∧
      a₁.val < (D b).stop ∧ (D d).first ≤ a₂.val ∧
      ∃ u ∈ Y₃, ∃ v ∈ Y₃, r ≤ Heat.mileage G (v-u) ∧ 𝓡 b d u v T := by
  obtain ⟨j,hj,hx₁,hx₂,hj'⟩ := hl
  have h₁ (j : 𝒟) (h : (𝒜 j).enters.2 ∈ Y₂) := hstep _ h _ (g.unit_step G j)
  have h₂ (j : 𝒟) (h : (𝒜 j).leaves.2 ∈ Y₂) := hstep _ h (𝒜 j).enters.2 (by rw [Heat.miles_comm]; exact g.unit_step G j)
  obtain ⟨a,b,hab,hc,hc',ha',hb',hz,he⟩ := hj.exits g.progress hsub h₁ h₂
    (hx hx₁) (hx hx₂) hj'
  have hlen : r ≤ Heat.mileage G ((𝒜 b).leaves.2 - (𝒜 a).enters.2) := by
    rcases he with ⟨e,hn⟩|⟨e,hn⟩
    · rw [e]; exact hfar _ hx₁ _ hn
    rw [Heat.miles_comm,e]; exact hfar _ hx₂ _ hn
  have hn : a ≠ b := by
    rintro rfl
    exact hr.not_ge (hlen.trans (by exact_mod_cast g.unit_step G a))
  obtain ⟨b₁,hb₁⟩ := tagged_of_change hc
  obtain ⟨b₂,hb₂⟩ := tagged_of_change hc'
  obtain ⟨l,u,_,hu,_,hu'⟩ := hb₁.interval r₀
  obtain ⟨v,w,hv₀,_,hv₀',_⟩ := hb₂.interval r₀
  have hl : a₁ < u := (pins_strict X I).lt_iff_lt.mp (ha'.2.trans_eq hu)
  have hh : v ≤ a₂ := (pins_strict X I).le_iff_le.mp (hv₀ ▸ hb'.1)
  exact ⟨b₁,b₂,fun h => hn (hb₁.unique g (h.symm ▸ hb₂)),hb₁.earlier r₀ g hb₂ hab hn,
    lt_trans hl hu',hv₀'.trans hh,_,(hz a .refl hab).1,_,(hz b hab .refl).2,hlen,a,b,hb₁,hb₂,hab,hz,rfl,rfl⟩

end AH.Census.Group
