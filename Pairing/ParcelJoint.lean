module

public import Pairing.ParcelSum
import Mathlib.Tactic.Positivity

/-! # Uniform simultaneous test for all subfamilies at common physical scales -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

variable [Fintype I] (i : I) {E q : ℝ}

theorem parcel_joint (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {X C B : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (δ : I → X) (Y : C → Finset X) (A₀ : ℕ),
          Simple δ → Separate δ Y → (∀ c, (Y c).card ≤ M) → (Fintype.card B:ℝ) ≤ 2^K →
          ∀ᶠ N in atTop, ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n))
              (V : Finset (Fin (side n))) (r : C → ℕ),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
              V.card ≤ A₀ →
              joint (original δ t U μ β i) (2*Z δ t U μ β) q r
                (fun T c => r c = 1 ∧ ¬localTest δ (Y c) S (A c) (P c) V T K L h t U β η) := by
  filter_upwards [parcel_tail i hM hE hq] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hk D η hD hη hη'
  refine ⟨a,ha,?_⟩
  intro t U μ β ht hU hc hμ hβ X C B _ _ _ _ _ _ δ Y A₀ hs hF hw hB
  let P (N : ℕ) (s : Finset C) := ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
    ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n))
      (V : Finset (Fin (side n))) (E' : Finset (Record X (side n))),
      N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
      (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
      V.card ≤ A₀ →
      (∀ T ∈ E', ∀ c ∈ s, ¬localTest δ (Y c) S (A c) (P c) V T K L h t U β η) →
      ∑ T ∈ E', original δ t U μ β i T ≤ 2*Z δ t U μ β * q^s.card
  have hz := Z_pos δ t U μ β
  have hl (s : Finset C) : ∀ᶠ N in atTop, s.Nonempty → P N s := by
    by_cases h₀ : s.Nonempty
    · let _ : Nonempty s := h₀.to_subtype
      have he := hF.restrict (f := fun j : s => j.val) Subtype.val_injective
      filter_upwards [h₁ t U μ β ht hU hc hμ hβ δ _ (Z δ t U μ β * q^s.card)
        A₀ hs he (fun j => hw j.val) hB (by positivity)] with N hh _
      intro L h hg n m S A P V E' hn hm hA hP hV hp
      have hj : Band S (A ∘ fun c : s => c.val) (β*scale t U) E D (2^K) :=
        ⟨hA.rim,hA.length,fun c => hA.dis c.val,fun c => hA.floor c.val,fun c => hA.cap c.val⟩
      have hv := hh.2 L h hg n m S _ (fun j : s => P j.val) V E' hn hm hj
        (fun j => hP j.val) hV (fun T hT j => hp T hT j.val j.property)
      rw [Fintype.card_coe,← two_mul,← mul_assoc] at hv
      exact hv
    exact Eventually.of_forall fun _ hn => (h₀ hn).elim
  filter_upwards [Filter.eventually_all.mpr hl] with N hN L h hg n m S A B' V r hn hm hA hP hV
  intro s h₀ E' he
  rcases E'.eq_empty_or_nonempty with h'|h'
  · rw [h',sum_empty]
    positivity
  obtain ⟨T,hT⟩ := h'
  rw [sum_congr rfl (show ∀ c ∈ s, r c = (fun _ => 1) c from fun c hc => (he T hT c hc).1),
    sum_const,smul_eq_mul,mul_one]
  exact hN s h₀ L h hg n m S A B' V E' hn hm hA hP hV fun T ht c hc =>
    (he T ht c hc).2

end AH.Census.Group.Parcel
