module

public import Pairing.CutOrder
public import Pairing.SumErasure

/-! # Path weights with a separate matching of cut ends for each path family -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore


variable {X I Ω κ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype Ω] [Fintype κ]
  {N : ℕ} {δ : I → X} {t U μ β : ℝ} {i : I} {B : ℝ}
  {f h : κ → Point X I N}

theorem forced_permute (T : Record X N) (hf : Function.Injective f) (e : Equiv.Perm κ) :
    forced δ t U μ β i f (h ∘ e) T = forced δ t U μ β i f h T := by
  unfold forced
  rw [force_pairing _ hf]

def amount (δ : I → X) (t U μ β : ℝ) (i : I) (good : Ω → Record X N → Prop) :=
  ∑ T, ((univ.filter fun o => good o T).card:ℝ) * original δ t U μ β i T

theorem ordered_price
    (W : Ω → Point X I N → Prop) (good : Ω → Record X N → Prop)
    (pay : Ω → Record X N → ℝ)
    (hm : ∀ T : Record X N, 0 ≤ Records.mass U β T)
    (hp : ∀ o T, 0 ≤ pay o T)
    (hf : Function.Injective f)
    (hs : ∀ o T, good o T → ∃ e : Equiv.Perm κ, original δ t U μ β i T ≤
      pay o (toggle (W o) T) * forced δ t U μ β i f (h ∘ e) (toggle (W o) T))
    (hc : ∀ T, ∑ o, pay o T ≤ B) :
    amount δ t U μ β i good ≤ B * ∑ T, forced δ t U μ β i f h T := by
  apply event_price W good pay hm hp _ hc
  intro o T hg
  obtain ⟨e,hp⟩ := hs o T hg
  rwa [forced_permute _ hf] at hp

theorem clock_price
    (W : Ω → Point X I N → Prop) (good : Ω → Record X N → Prop)
    (pay : Ω → Record X N → ℝ)
    (hm : ∀ T : Record X N, 0 ≤ Records.mass U β T)
    (hp : ∀ o T, 0 ≤ pay o T)
    (hf : Function.Injective f)
    (hs : ∀ o T, good o T → ∃ e : Equiv.Perm κ, original δ t U μ β i T ≤
      pay o T * forced δ t U μ β i f (h ∘ e) (toggle (W o) T))
    (he : ∀ o T T', sameClock T T' → pay o T = pay o T')
    (hc : ∀ T, ∑ o, pay o T ≤ B) :
    amount δ t U μ β i good ≤ B * ∑ T, forced δ t U μ β i f h T := by
  apply ordered_price W good pay hm hp hf _ hc
  intro o T hg
  rw [← he o _ _ (toggle_clock (W o) T)]
  exact hs o T hg

end AH.Sweep.Panel
