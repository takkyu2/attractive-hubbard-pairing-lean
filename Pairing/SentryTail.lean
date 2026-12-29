module

public import Pairing.SentrySlab

/-! # Simultaneous estimate in original determinant-square mass -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep.Panel Filter Topology


variable {M : ℕ} {E q : ℝ} {I : Type} [Fintype I] (i : I)

theorem equipped_tail (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ) (A₀ : ℕ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          ∀ᶠ N in atTop, Fine D η (dilate t U) ∧
            ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n))
              (V : Finset (Fin (side n))) (E' : Finset (Record X (side n))),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
              V.card ≤ A₀ →
              (∀ T ∈ E', ∀ c, ¬Equipped e δ F c S (A c) (P c) V T K L h t U β η) →
              ∑ T ∈ E', original δ t U μ β i T ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [sentry_prepared i hM hE hq] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hk D η hD hη hη'
  refine ⟨a,ha,?_⟩
  intro t U μ β ht hU hc hμ hβ J X C B _ _ _ _ _ _ _ e δ F ε A₀ hs hF hw hB hε
  have hv := h₁ t U μ β ht hU hc hμ hβ e δ F (ε/2) hs hF hw hB (half_pos hε)
  filter_upwards [hv,Sweep.idle_tail δ t μ i A₀ hU hβ (half_pos hε)] with N hN hh
  refine ⟨hN.1,?_⟩
  intro L h hg
  have hu := hN.2 L h hg
  intro n m S A P V E' hn he hA hP hV hp
  let Q (T : Record X (side n)) := ∀ j ∈ V, T j = none
  have h₁ := hu n m S A P (fun T => if T ∈ E'.filter Q then 1 else 0) hn he hA hP
    (fun _ => by split <;> norm_num) (fun T hT c hc' => by
      split at hT
      · rename_i hq
        exact hp T (mem_filter.mp hq).1 c ⟨hc'.1,hc'.2,(mem_filter.mp hq).2⟩
      exact lt_irrefl _ hT)
  simp only [fullSample,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter] at h₁
  have h₂ := hh n hn V (E'.filter fun T => ¬Q T) hV fun T hT => by
    by_contra! hn'
    exact (mem_filter.mp hT).2 hn'
  rw [← sum_filter_add_sum_filter_not E' Q]
  exact (add_le_add h₁ h₂).trans_eq (by rw [add_assoc,add_halves])

end AH.Census.Group
