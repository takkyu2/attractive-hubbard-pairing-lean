module

public import Pairing.GasPrecision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous high-probability control of internal determinants in the full trace -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

theorem exists_read {n : ℕ} {J C B : Type} (F : J → C) (c : C) (A : B → Bin n) (R : Tape n J) :
    ∃ u : B → Bits J, ∀ i, readsWhenStill F c (A i) R (u i) := by
  have hh (i : B) : ∃ u : Bits J, readsWhenStill F c (A i) R u := by
    by_cases he : stays F c (A i) R
    · obtain ⟨u,hu⟩ := he
      exact ⟨u,fun _ => hu⟩
    exact ⟨fun _ => false,fun h => (he h).elim⟩
  exact Classical.axiomOfChoice hh

variable {I : Type} [Fintype I] (i : I) {M : ℕ} {E q ε ν : ℝ}

theorem exchange_law (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧
      ∀ D η : ℝ, 0 < D → 0 < η → η ≤ η₀ →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β ν : ℝ), 0 < t → 0 < U → t/U < ξ → 0 < β →
        0 ≤ ν → ν ≤ 1 → μ = chem (Fintype.card I) t U ν →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ζ : ℝ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ζ →
          ∀ᶠ N in atTop, ∃ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h ∧
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (f : Record X (side n) → ℝ),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, fills S (A c)) → (∀ c b, Straight (A c b)) →
              (∀ T, f T ≤ 1) →
              (∀ T, 0 < f T → ∀ c, ¬(Prepared e δ F c S (A c) T K L h t U β η ∧
                priced e δ F c S (A c) T L t U β ν ε i)) →
              fullSample δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ζ := by
  filter_upwards [prepared_law i hM hE hq,bin_error_limit (Fintype.card I) M E hε] with K hK h₀
  obtain ⟨η₀,hη₀,h₁,h₂⟩ := h₀
  refine ⟨η₀,hη₀,h₁,fun D η hD hη h₃ => ?_⟩
  have he := h₃.trans h₁
  obtain ⟨a,ha,h₄⟩ := hK D η hD hη (by linarith only [he])
  obtain ⟨b,hb,h₅⟩ := gas_small hε hD hη (h₂ η hη h₃)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t U μ β ν ht hU hc hβ hn hv hμ J X C B _ _ _ _ _ _ _ e δ F ζ hd hF hw hB hζ
  have hμ' : μ ≤ -U/2 := by
    have hh : (1:ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩ : 1 ≤ Fintype.card I)
    rw [hμ,chem]
    have hz : ν-4*Fintype.card I ≤ 0 := by linarith only [hh,hv]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hz (by unfold scale; positivity)) (by norm_num))
  have h₆ := h₄ t U μ β ht hU (lt_min_iff.mp hc).1 hμ' hβ e δ F ζ hd hF hw hB hζ
  obtain ⟨hf,hy,hg⟩ := h₅ t U ht hU (lt_min_iff.mp hc).2
  filter_upwards [h₆,hg β] with N hN hg'
  obtain ⟨L,h,hl,hu⟩ := hN
  refine ⟨L,h,hl,?_⟩
  intro n m S A f hN he' hA hs hs' hv' hh
  subst N
  apply hu n m S A f rfl he' hA hv'
  intro T hp c hr
  exact hh T hp c ⟨hr,hr.gas_bound ht hU hβ hn hv hη he hw hd hf hy hl (hs c)
    (hs' c) hE hA.length (hA.floor c) (hA.cap c) hg' i⟩

end AH.Census.Group
