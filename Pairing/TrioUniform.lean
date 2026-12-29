module

public import Pairing.TrioSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Volume-independent coupling cutoff simultaneously for all the physical window bounds -/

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

def Offer (i : I) (A K q W M B₁ a Z : ℕ) (r η b' ξ : ℝ) :=
  ∀ (t U μ β ν : ℝ), 0 < t → 0 < U → t/U < ξ → 0 < β → 0 ≤ ν → ν ≤ 1 →
    μ = chem (Fintype.card I) t U ν →
    ∀ {X C : Type} [Fintype X] [AddCommGroup X] [Fintype C]
      (δ : I → X) (V : C → Finset X) (B₀ m l : ℕ) (G : Grid δ (side l)),
      Simple δ → (∀ c, (V c).card ≤ M) → Fintype.card I ≤ 3 →
      1 ≤ (β*scale t U)/(side m:ℝ) → (β*scale t U)/(side m:ℝ) ≤ 4/3 →
      Conditions δ t U μ β ν η b' q W a Z m ∧
      ∀ᶠ N in atTop, Sampled δ V t U μ β η r i G A K q W M B₀ B₁ m N

theorem offer (i : I) (A B₁ Z : ℕ) (hM : 0 < M) (ha : 300 ≤ a) (hb : 256 ≤ b')
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ K in atTop, ∀ q W, Sizes A K q W → 8 ≤ q →
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ ξ : ℝ, 0 < ξ ∧ Offer i A K q W M B₁ a Z r η b' ξ := by
  have hp : 0 ≤ (schedule A) := by unfold schedule; positivity
  filter_upwards [Parcel.uniform i B₁ hM hp hr hr',fixed_pair 𝑑₅ M (schedule A)]
    with K hk hf q W s hq
  filter_upwards [hf] with η he
  obtain ⟨h₁,h₂,hη,hη',h₃⟩ := he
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
