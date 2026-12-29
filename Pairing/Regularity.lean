module

public import Pairing.OrdinaryLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Arbitrarily small geometric base, uniformly in system size and inverse temperature -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {M K : ℕ} {d E D q r η t U : ℝ}

theorem large_field (hd : 0 < d) (hM : 0 < M) (hr : 4 ≤ r) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ξ →
      2*t ≤ U ∧ r ≤ premium t U d M := by
  have hr₀ : 0 < r := by linarith
  refine ⟨min (1/2) (1/(256*d*M*r)),by positivity,?_⟩
  intro t U ht hU h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [div_lt_div_iff₀ hU (by positivity)] at h₁ h₂
  exact ⟨by linarith only [h₁],(le_div_iff₀ (by positivity : 0 < 256*d*M*t)).mpr
    (by linarith only [h₂])⟩

theorem choose_field (M : ℕ) (d E : ℝ) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, 4 ≤ (2:ℝ)^K ∧ regionPrice M d (6*E+1) ≤ 2^K*(q/64) := by
  have h₁ : Tendsto (fun K : ℕ => (2:ℝ)^K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (h₁.eventually (eventually_ge_atTop 4)).and
    ((h₁.atTop_mul_const (by positivity : 0 < q/64)).eventually (eventually_ge_atTop _))

variable {I : Type} [Fintype I] (i : I)

theorem regularity (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          regularLaw e i δ F t U μ β (2^K) E D q η ε K B := by
  let _ : Nonempty I := ⟨i⟩
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [choose_field M (Fintype.card I) E hq] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := large_field hd hM hk.1
  obtain ⟨b,hb,h₂⟩ := eventually_dilate (tune M K E (2^K) hD hη)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t U μ β ht hU hc hμ hβ J X C B _ _ _ _ _ _ _ e δ F ε hs hF hw hB hε
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc
  obtain ⟨h₃,h₄⟩ := h₁ t U ht hU hc₁
  exact ordinary_law e i hs ht hU h₃ hμ hβ hF hw hM hk.1 h₄ hB hε hη hη'
    le_rfl hE hq hk.2 (h₂ t U ht hU hc₂)

end AH.Census.Group
