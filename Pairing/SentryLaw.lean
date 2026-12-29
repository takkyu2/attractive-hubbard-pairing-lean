module

public import Pairing.Sentry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Joint geometric bound for changes in any number of thin test intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records


open Filter Topology
variable {J X I C B : Type} [Fintype C] [Nonempty C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (i : I) {δ : I → X} {F : J → C}
  {n : ℕ} {t U μ β ε r E D q η : ℝ} {M K : ℕ}
local notation "τ₀" => (β*scale t U)
local notation "W" => Sweep.Panel.original δ t U μ β i

theorem sentry_original (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hE : 0 ≤ E) (hq : 0 < q) (hε : 0 < ε)
    (hp : regionPrice M (Fintype.card I) (6*E+1) ≤ r*(q/64)) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n))
      (A : C → Finset (Coord n)) (V : Finset (Record X (side n))),
      N = side n → side n = m+m → (border S).card ≤ 2 → duration S τ₀ ≤ E →
      (∀ c, r^2 * duration (S ∩ A c) τ₀ ≤ 1) →
      (∀ T ∈ V, ∀ c, motionAt F c S (A c) (projected e S T)) →
      ∑ T ∈ V, W T ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [sentry_sample e i hs ht hU hcold hμ hβ hF hw hm hr hg hE hq hε hp,
    Records.mass_nonneg X hU.le hβ.le] with N h hn n m S A V hN hm' hb hd ha hv
  let f (R : Tape n J) : ℝ := if ∀ c, motionAt F c S (A c) R then 1 else 0
  have h₁ (R) : 0 ≤ f R := by unfold f; split <;> norm_num
  have h₂ (R) : f R ≤ 1 := by unfold f; split <;> norm_num
  refine le_trans ?_ (h n m S A f hN hm' hb hd ha h₁ h₂ (by
    intro R hR
    unfold f at hR
    split at hR
    · assumption
    exact (lt_irrefl _ hR).elim))
  subst N
  change _ ≤ ∑ T, f (projected e S T) * W T
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ V)
    (fun T _ _ => mul_nonneg (h₁ _) (mul_nonneg (hn T) (sq_nonneg _))))
  exact sum_le_sum fun T hT => by rw [show f (projected e S T) = 1 from ite_eq_left (hv T hT),one_mul]

theorem sentry_law (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
      ∀ {J X C : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
        (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ),
        Simple δ → apart e δ F → width F M → 0 < ε →
        ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n))
          (A : C → Finset (Coord n)) (V : Finset (Record X (side n))),
          N = side n → side n = m+m → (border S).card ≤ 2 → duration S (β*scale t U) ≤ E →
          (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ A c) (β*scale t U) ≤ 1) →
          (∀ T ∈ V, ∀ c, motionAt F c S (A c) (projected e S T)) →
          ∑ T ∈ V, Sweep.Panel.original δ t U μ β i T ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  let _ : Nonempty I := ⟨i⟩
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [choose_field M (Fintype.card I) E hq] with K hk
  obtain ⟨ξ,hξ,h⟩ := large_field hi hM hk.1
  refine ⟨ξ,hξ,?_⟩
  intro t U μ β ht hU hsmall hμ hβ J X C _ _ _ _ _ e δ F ε hs hF hw hε
  obtain ⟨hc,hg⟩ := h t U ht hU hsmall
  exact sentry_original e i hs ht hU hc hμ hβ hF hw hM hk.1 hg hE hq hε hk.2

end AH.Census.Group
