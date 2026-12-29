module

public import Pairing.TrioCadence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Admissible observation scheme at the chosen resolution -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Sweep.Beacon Sweep.Panel Filter Topology

variable {d M K A k s L n m : ℕ} {H η R z y x ν t U β ε : ℝ}

variable {q W a Z h : ℕ} {b' : ℝ}

open Spectral
variable {X I C : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype C]
    {δ : I → X} {μ r ξ : ℝ} {B B₀ B₁ l N b : ℕ} {i : I} {G : Grid δ (side l)}
    {V : C → Finset X}
local notation "𝑑₅" => Fintype.card I

theorem offer_precision (i : I) (A B₁ Z : ℕ) (hM : 0 < M) (ha : 300 ≤ a) (hb : 256 ≤ b')
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ K in atTop, ∀ q W, Sizes A K q W → 8 ≤ q →
      ∃ ξ : ℝ, 0 < ξ ∧ Offer i A K q W M B₁ a Z r (precision A K) b' ξ := by
  have hp : 0 ≤ (schedule A) := by unfold schedule; positivity
  have hf := ((precision_zero A).mul_const (schedule A))
  rw [zero_mul] at hf
  filter_upwards [Parcel.uniform i B₁ hM hp hr hr',
    (precision_fixed 𝑑₅ 0 M A (schedule A)).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    (precision_fixed 𝑑₅ 1 M A (schedule A)).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    (precision_zero A).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hf.eventually (ge_mem_nhds zero_lt_one)] with K hk h₁ h₂ hη' h₃ q W s hq
  let η := precision A K
  change η ≤ 1/2 at hη'
  have hη : 0 < η := precision_pos _ _
  obtain ⟨ξ₁,hξ₁,hp₁⟩ := hk (bottom q W) η s.rate.1 hη (by linarith only [hη'])
  obtain ⟨ξ₂,hξ₂,hp₂⟩ := eventually_dilate
    ((s.lower a Z b' hη).and (pulse_pair 𝑑₅ M K B₁ (schedule A)))
  refine ⟨min ξ₁ ξ₂,lt_min hξ₁ hξ₂,?_⟩
  intro t U μ β ν ht hU hξ hβ hn hv hμ X C _ _ _ δ V B₀ m l G hs hw hd hl hh
  obtain ⟨hc,hc'⟩ := lt_min_iff.mp hξ
  obtain ⟨hy,hy'⟩ := hp₂ t U ht hU hc'
  have h₄ : Conditions δ t U μ β ν η b' q W a Z m :=
    ⟨hd,hs,ht,hU,hβ,hn,hv,hμ,chemical i ht hU hv hμ,hη,hη',ha,hb,hy,hl,hh,hq⟩
  have hne : 0 < periods A q := Nat.mul_pos (by unfold runLength; omega) s.many
  let _ : NeZero (periods A q) := ⟨hne.ne'⟩
  have h₅ : (Fintype.card (Slot (periods A q)):ℝ) ≤ 2^K := by
    rw [slots_count]
    exact_mod_cast s.low
  exact ⟨h₄,sampled h₄ h₃ ⟨h₁,h₂⟩ hy'
    (hp₁ t U μ β ν ht hU hc hβ hn hv hμ δ V B₀ m l G hs hw h₅ hd
      ((one_le_div (by positivity)).mp hl))⟩

end AH.Census.Group.Trio
