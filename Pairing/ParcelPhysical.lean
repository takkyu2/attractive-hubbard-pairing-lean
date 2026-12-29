module

public import Pairing.ParcelScale
import Mathlib.Tactic.Linarith

/-! # Geometric failure law at all volumes and temperatures with fixed coupling cutoff -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

open Sweep.Beacon
variable [Fintype I] (i : I) {E q : ℝ}

theorem physical (A₁ : ℕ) (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β ν : ℝ), 0 < t → 0 < U → t/U < ξ → 0 < β → 0 ≤ ν → ν ≤ 1 →
        μ = chem (Fintype.card I) t U ν →
        ∀ {X C B : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (δ : I → X) (Y : C → Finset X) (A₀ m' l : ℕ)
          (G : Spectral.Grid δ (side l)),
          Simple δ → Separate δ Y → (∀ c, (Y c).card ≤ M) → (Fintype.card B:ℝ) ≤ 2^K →
          Fintype.card I ≤ 3 → (side m':ℝ) ≤ β*scale t U →
          ∀ᶠ N in atTop, ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
            ∀ (n m k : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n))
              (V : Finset (Fin (side n))) (r : C → ℕ) (Z' : C → Finset (Label m' X))
              (E' : Finset (Record X (side n))),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
              V.card ≤ A₀ → side n = side m'*k → 0 < k →
              Sweep.Beacon.spaced G Z' r → (∀ c, (Z' c).card ≤ A₁) → (∀ c, 0 < r c) →
              (∀ T ∈ E', ∀ c, unavailable (home (Y c)) δ (fun _ => ()) () S (A c) (P c)
                V T K L h t U μ β η i G k (Z' c) (r c)) →
              ∑ T ∈ E', original δ t U μ β i T ≤ Z δ t U μ β * (4*q)^(∑ c, r c) := by
  filter_upwards [unavailable_tail i hM hE hq hq'] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hk D η hD hη hη'
  obtain ⟨b,hb,h₂⟩ := shadow_scales A₁ hq
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t U μ β ν ht hU hc hβ hn hv hμ X C B _ _ _ _ _ _ δ Y A₀ m' l G hs hF hw hB hd hm
  subst μ
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc
  obtain ⟨hy,h₃,h₄⟩ := h₂ t U ht hU hc₂
  have hu := shadow_mu ht hU hy hd (Fintype.card_pos_iff.mpr ⟨i⟩) hn hv
  exact h₁ t U _ β ht hU hc₁ hu.1 hβ δ Y A₀ A₁ m' l G hs hF hw hB hd hu.2
    (by linarith) (shadow_hopping ht hU hy hd) (shadow_time ht hU hy hm) h₃ h₄

end AH.Census.Group.Parcel
