module

public import Pairing.ParcelJoint
public import Pairing.FogJoint
public import Pairing.SentryBlot
import Mathlib.Tactic.Positivity

/-! # Mixed failures in separated boxes decay geometrically with total radius -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

open Sweep.Beacon
variable [Fintype I] (i : I) {E q : ℝ}

theorem unavailable_tail (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {X C B : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (δ : I → X) (Y : C → Finset X) (A₀ A₁ m' l : ℕ)
          (G : Spectral.Grid δ (side l)),
          Simple δ → Separate δ Y → (∀ c, (Y c).card ≤ M) → (Fintype.card B:ℝ) ≤ 2^K →
          Fintype.card I ≤ 3 → |μ+U/2| ≤ t → 1024 ≤ dilate t U →
          512*Fintype.card I*t*(dilate t U)^16 ≤ U →
          128*(side m':ℝ)*Real.log (dilate t U) ≤ β*U →
          (A₁:ℝ) * (65536 / (dilate t U)^5) ≤ 1 → 4*Real.exp 1/dilate t U ≤ q^2 →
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
  filter_upwards [parcel_joint i hM hE (by positivity : 0 < q^2)] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hk D η hD hη hη'
  refine ⟨a,ha,?_⟩
  intro t U μ β ht hU hc hμ hβ X C B _ _ _ _ _ _ δ Y A₀ A₁ m' l G hs hF hw hB
    hd hμ' hb h₃ h₄ h₅ h₆
  filter_upwards [h₁ t U μ β ht hU hc hμ hβ δ Y A₀ hs hF hw hB,
    fog_joint (C := C) i G hs hd ht hU hμ' hβ hb h₃ h₄ h₅ h₆]
      with N hg hf L h hr n m k S A P V r Z' E' hn hm hA hP hV hn' hk' hZ hZ' hr' he
  exact (hg L h hr n m S A P V r hn hm hA hP hV).mix
    (hf n k m hn hm hn' hk' Z' r hZ hZ' hr') (Z_pos ..).le hq.le hq' hr' he

end AH.Census.Group.Parcel
