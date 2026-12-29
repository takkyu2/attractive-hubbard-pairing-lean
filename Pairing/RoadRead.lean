module

public import Pairing.RoadSignal

/-! # Distinct sampling times for the two sides and agreement with the initial field -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {n : ℕ} {I B X J : Type} [Fintype I] [Fintype B] [Fintype X] [AddCommGroup X]
    {δ : I → X} {A : B → Bin n} {T : Record X (side n)}
    {φ : Node X I (side n) → ℝ} {S : Finset (Coord n)} {L : ℕ} {b b' : B}
    {u : Fin (side n)} {i i' k : ℕ} {p q : Bool} {x y : X} {V W : X → Prop}
    {base : Finset (Block X I n)}
local notation "𝕒" => (fun b => Bin.first (A b))
local notation "𝕓" => (A b)
local notation "𝕘" => (Detected T φ 𝕓 x)
local notation "𝕙" => (Road δ T A φ base V)
local notation "𝕜" => (Bin.first 𝕓)
local notation "𝕡" => (Pulse.physical I T φ)

local notation "𝕢" => (Traffic.here 𝕙)
local notation "𝕤" => (Traffic.field 𝕙 𝕒)
local notation "𝕦" => (𝕢 𝕜 x)
local notation "𝕧" => (𝕢 (𝕜+1) x)

variable (r : Ribbon S A L)
include r

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem second_ne_first : (A b).first + 1 ≠ (A b').first := by
  intro he
  have h (c : B) : 1 < (A c).len := by have := r.pos; have := r.long c; omega
  have ht : (A b).stage 1 = (A b').stage 0 :=
    Fin.ext (((r.straight b) 1 (h b)).trans he)
  have h₁ : Wire.zIndex n ((A b).stage 1) ∈ (A b).indices := by
    simpa [Bin.stage] using (A b).slot_mem (h b)
  have h₂ : Wire.zIndex n ((A b').stage 0) ∈ (A b').indices := by
    simpa [Bin.stage] using (A b').slot_mem (Nat.zero_lt_of_lt (h b'))
  rw [ht] at h₁
  by_cases hh : b = b'
  · subst b'; omega
  exact disjoint_left.mp (r.fill.1.dis _ _ hh) h₁ h₂

theorem Road.pre : 𝕦 = true ↔ 𝕘 false := by
  rw [Road,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨b,.inl ⟨rfl,h⟩⟩⟩
  rintro ⟨b',⟨he,h⟩|⟨he,_⟩⟩
  · obtain rfl := rank_first r he
    exact h
  exact (second_ne_first r he.symm).elim

theorem Road.post : 𝕧 = true ↔ 𝕘 true ∨ ¬V x := by
  rw [Road,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨b,.inr ⟨rfl,h⟩⟩⟩
  rintro ⟨b',⟨he,_⟩|⟨he,h⟩⟩
  · exact (second_ne_first r he).elim
  obtain rfl := rank_first r (Nat.succ.inj he)
  exact h

theorem Road.samples (hf : 𝕡) : Samples T A φ 𝕤 := by
  intro b' l y p' hl hp hh
  have he := (Road.pre r (φ := φ) (V := V) (base := base) (δ := δ)).trans
    (initial_signal (A := A) (b := b') hl hp hh)
  have hv := hf _ _ _ ((fine_some I T).mpr ⟨_,rfl,hp⟩)
  rw [Traffic.field,bit]
  rcases hv with h|h
  · rw [h,ite_eq_right (fun ha => he.mp ha h)]
  rw [h,ite_eq_left (he.mpr (by rw [h]; exact one_ne_zero))]

end AH.Census.Group.Heat.Motion.Passage
