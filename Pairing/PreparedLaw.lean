module

public import Pairing.PinnedSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform regularity with actual sweep amplitudes and all clocks included -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {n : ℕ} {X I J C B : Type} [AddCommGroup X] [Fintype B]
  (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
  (A : B → Bin n) (T : Record X (side n)) (K L h : ℕ) (t U β η : ℝ)

def projected := readout (shown e S) T

structure Prepared : Prop where
  clean : Legible e δ F c A (projected e S T) K L h (dt (side n)*(β*U/2)) η
  rates : calibrated F c A (projected e S T) h t U β η
  loss : Sweep.lost T * (β*U/2) ≤ η/dilate t U

variable {e δ F c S A T K L h t U β η}

theorem Prepared.live_rates (hp : Prepared e δ F c S A T K L h t U β η)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (hc : η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (b : B) {j k : J} (hj : F j = c) (hk : F k = c) (hn : j ≠ k) :
    |liveMass T (A b) (projected e S T) j k t β h - duration (A b).indices (β*scale t U)| <
      6*η*duration (A b).indices (β*scale t U) := by
  obtain ⟨ha,hb⟩ := sweep_mass ht hβ hg hp.loss hη hc (A b) (projected e S T) j k
  exact relative_mass (sum_nonneg fun _ _ => sq_nonneg _) hη
    (by unfold duration scale dt; positivity) (hp.rates b j k hj hk hn) ha hb

variable [Fintype I] (i : I) {M : ℕ} {E q : ℝ}

theorem prepared_law (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          ∀ᶠ N in atTop, ∃ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h ∧
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (f : Record X (side n) → ℝ),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ T, f T ≤ 1) →
              (∀ T, 0 < f T → ∀ c, ¬Prepared e δ F c S (A c) T K L h t U β η) →
              fullSample δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [window_law i hM hE hq] with K hK D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hK D η hD hη hη'
  refine ⟨a,ha,?_⟩
  intro t U μ β ht hU hc hμ hβ J X C B _ _ _ _ _ _ _ e δ F ε hs hF hw hB hε
  have hv := h₁ t U μ β ht hU hc hμ hβ e δ F (ε/2) hs hF hw hB (half_pos hε)
  have hy : 0 < η/dilate t U/(β*U/2) := by unfold dilate; positivity
  filter_upwards [hv,restrict_test (J := J) δ t μ i hU hβ hy (half_pos hε)] with N hN hh
  obtain ⟨L,h,hg,hu⟩ := hN
  refine ⟨L,h,hg,?_⟩
  intro n m S A f hn he hA hf hp
  subst N
  let P (R : Tape n J) := ∀ c, ¬(Legible e δ F c (A c) R K L h (dt (side n)*(β*U/2)) η ∧
    calibrated F c (A c) R h t U β η)
  have he' := hu n m S A (fun R => @ite ℝ (P R) (Classical.propDecidable _) 1 0) rfl he hA
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num) (fun R h => by
      split at h
      · assumption
      exact (lt_irrefl _ h).elim)
  have hs' : ∀ T, 0 < f T → Sweep.lost T < η/dilate t U/(β*U/2) →
      P (readout (shown e S) T) := by
    intro T ht' hl c hg
    exact hp T ht' c ⟨hg.1,hg.2,((lt_div_iff₀ (by positivity : 0 < β*U/2)).mp hl).le⟩
  apply (hh n rfl e S P f hf hs').trans
  have hq' := add_le_add_left he' (ε/2)
  rw [add_assoc,add_halves] at hq'
  exact hq'

end AH.Census.Group
