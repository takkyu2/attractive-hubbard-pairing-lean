module

public import Pairing.Parcel

/-! # A joint failure estimate for the individual box tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

def localTest (δ : I → X) (A : Finset X) (S : Finset (Coord n)) (D : B → Bin n)
    (P : Finset (Coord n)) (V : Finset (Fin (side n))) [Fintype B]
    (T : Record X (side n)) (K L h : ℕ) (t U β η : ℝ) :=
  Equipped (home A) δ (fun _ => ()) () S D P V T K L h t U β η

variable [Fintype I] (i : I) {E q : ℝ}

theorem parcel_tail (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {X C B : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (δ : I → X) (Y : C → Finset X) (ε : ℝ) (A₀ : ℕ),
          Simple δ → Separate δ Y → (∀ c, (Y c).card ≤ M) → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          ∀ᶠ N in atTop, Fine D η (dilate t U) ∧
            ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n))
              (V : Finset (Fin (side n))) (E' : Finset (Record X (side n))),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
              V.card ≤ A₀ →
              (∀ T ∈ E', ∀ c, ¬localTest δ (Y c) S (A c) (P c) V T K L h t U β η) →
              ∑ T ∈ E', original δ t U μ β i T ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [equipped_tail i hM hE hq] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := hk D η hD hη hη'
  refine ⟨a,ha,?_⟩
  intro t U μ β ht hU hc hμ hβ X C B _ _ _ _ _ _ δ Y ε A₀ hs hF hw hB hε
  filter_upwards [h₁ t U μ β ht hU hc hμ hβ (pack hF) δ (region Y)
    ε A₀ hs hF.packed (packed_width hw) hB hε] with N hh
  refine ⟨hh.1,?_⟩
  intro L h hg n m S A P V E' hn he hA hP hV hp
  subst N
  exact hh.2 L h hg n m S A P V E' rfl he hA hP hV fun T hT c h₀ =>
    hp T hT c ((localize hF c).equipped h₀ ht hU hβ hη hh.1 hg (hA.floor c))

end AH.Census.Group.Parcel
