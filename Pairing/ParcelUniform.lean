module

public import Pairing.ParcelPhysical
public import Pairing.FixedMass
public import Pairing.WideWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common time grids and all disjoint subsets of a finite list of parcels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology Sweep.Beacon Veil

variable {X I C B : Type} [AddCommGroup X] [Fintype X] [Fintype I]
  {δ : I → X} {Y : C → Finset X} {n K M L h N A₀ A₁ m' l : ℕ}
  {t U μ β ν η E D q : ℝ} {i : I} {G : Spectral.Grid δ (side l)}

def Simultaneous (δ : I → X) (Y : C → Finset X) (t U μ β η E D q : ℝ) (i : I)
    (G : Spectral.Grid δ (side l)) (K A₀ A₁ m' N : ℕ) (B : Type) [Fintype B] :=
  ∀ (W : Finset C), W.Nonempty → Separate δ (fun a : ↥W => Y a.val) →
    ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
      ∀ (n m k : ℕ) (S : Finset (Coord n)) (A : B → Bin n) (P : Finset (Coord n))
        (V : Finset (Fin (side n))) (r : ↥W → ℕ) (Z' : C → Finset (Label m' X))
        (E' : Finset (Record X (side n))),
        N = side n → side n = m+m → Band S (fun _ : Unit => A) (β*scale t U) E D (2^K) →
        ((2:ℝ)^K)^2 * duration (S ∩ P) (β*scale t U) ≤ 1 →
        V.card ≤ A₀ → side n = side m'*k → 0 < k →
        Sweep.Beacon.spaced G (fun c : ↥W => Z' c.val) r →
        (∀ c, (Z' c).card ≤ A₁) → (∀ c, 0 < r c) →
        (∀ T ∈ E', ∀ c : ↥W, unavailable (home (Y c.val)) δ (fun _ => ()) () S A P
          V T K L h t U μ β η i G k (Z' c.val) (r c)) →
        ∑ T ∈ E', original δ t U μ β i T ≤ Z δ t U μ β * (4*q)^(∑ c, r c)

theorem uniform (i : I) (A₁ : ℕ) (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β ν : ℝ), 0 < t → 0 < U → t/U < ξ → 0 < β → 0 ≤ ν → ν ≤ 1 →
        μ = chem (Fintype.card I) t U ν →
        ∀ {X C B : Type} [Fintype X] [AddCommGroup X] [Fintype C]
          [Fintype B] [Nonempty B] (δ : I → X) (Y : C → Finset X) (A₀ m' l : ℕ)
          (G : Spectral.Grid δ (side l)),
          Simple δ → (∀ c, (Y c).card ≤ M) → (Fintype.card B:ℝ) ≤ 2^K →
          Fintype.card I ≤ 3 → (side m':ℝ) ≤ β*scale t U →
          ∀ᶠ N in atTop, Simultaneous δ Y t U μ β η E D q i G K A₀ A₁ m' N B := by
  filter_upwards [physical i A₁ hM hE hq hq'] with K hk D η hD hη hη'
  obtain ⟨ξ,hξ,hf⟩ := hk D η hD hη hη'
  refine ⟨ξ,hξ,?_⟩
  intro t U μ β ν ht hU hc hβ hn hv hμ X C B _ _ _ _ _ δ Y A₀ m' l G hs hw hB hd hm
  unfold Simultaneous
  apply eventually_all.mpr
  intro W
  by_cases hh : W.Nonempty ∧ Separate δ (fun a : ↥W => Y a.val)
  · let _ : Nonempty ↥W := hh.1.to_subtype
    filter_upwards [hf t U μ β ν ht hU hc hβ hn hv hμ (B := B) δ _ A₀ m' l G hs hh.2
      (fun c => hw _) hB hd hm] with N hN _ _ L h hg n m k S A P V r Z' E' h₁ h₂ hb hp hV he
        h₃ h₄ h₅ h₆ h₇
    exact hN L h hg n m k S (fun _ => A) (fun _ => P) V r (fun c => Z' c.val)
      E' h₁ h₂ ⟨hb.rim,hb.length,fun _ => hb.dis (),fun _ => hb.floor (),fun _ => hb.cap ()⟩
        (fun _ => hp) hV he h₃ h₄ (fun c => h₅ _) h₆ h₇
  exact Eventually.of_forall fun _ h₁ h₂ => (hh ⟨h₁,h₂⟩).elim

end AH.Census.Group.Parcel
