module

public import Pairing.CandidateRate

/-! # Uniform joint tail with physical admissible window rates -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {I : Type} [Fintype I] (i : I) {M : ℕ} {E q : ℝ}

theorem window_law (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          ∀ᶠ N in atTop, ∃ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h ∧
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (f : Tape n J → ℝ),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
              (∀ R, 0 < f R → ∀ c,
                ¬(Legible e δ F c (A c) R K L h (dt N*(β*U/2)) η ∧
                  calibrated F c (A c) R h t U β η)) →
              sample e S δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [regularity i hM hE hq] with K hK D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hK D η hD hη hη'
  obtain ⟨b,hb,h₂⟩ := eventually_dilate (eventually_fine hD hη)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t U μ β ht hU hc hμ hβ J X C B _ _ _ _ _ _ _ e δ F ε hs hF hw hB hε
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc
  have hf := h₂ t U ht hU hc₂
  have hu := h₁ t U μ β ht hU hc₁ hμ hβ e δ F ε hs hF hw hB hε
  unfold regularLaw at hu
  filter_upwards [hu] with N hN
  obtain ⟨L,h,hg,hh⟩ := hN
  refine ⟨L,h,hg,?_⟩
  intro n m S A f hn he hA h₃ h₄ hp
  subst N
  exact hh n m S A f rfl he hA h₃ h₄ fun R hv c hl =>
    hp R hv c ⟨hl,hl.physical ht hU hβ hf hg hη (hA.floor c)⟩

end AH.Census.Group
