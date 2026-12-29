module

public import Pairing.SentryMesh
public import Pairing.PreparedLaw
import Mathlib.Tactic.Positivity

/-! # Prepared scans with simultaneous quiescence on chosen short windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records


open Filter Topology
variable {M K : ℕ} {d E D q r η t U : ℝ}

theorem sentry_field (M : ℕ) (d E : ℝ) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, 4 ≤ (2:ℝ)^K ∧ regionPrice M d (6*E+2) ≤ 2^K*(q/64) := by
  have h₁ : Tendsto (fun K : ℕ => (2:ℝ)^K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (h₁.eventually (eventually_ge_atTop 4)).and
    ((h₁.atTop_mul_const (by positivity : 0 < q/64)).eventually (eventually_ge_atTop _))

variable {I : Type} [Fintype I] (i : I)

theorem sentry_prepared (hM : 0 < M) (hE : 0 ≤ E) (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, ∀ D η : ℝ, 0 < D → 0 < η → η ≤ 1 →
      ∃ ξ : ℝ, 0 < ξ ∧
        ∀ (t U μ β : ℝ), 0 < t → 0 < U → t/U < ξ → μ ≤ -U/2 → 0 < β →
        ∀ {J X C B : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype C] [Nonempty C]
          [Fintype B] [Nonempty B] (e : J ↪ X) (δ : I → X) (F : J → C) (ε : ℝ),
          Simple δ → apart e δ F → width F M → (Fintype.card B:ℝ) ≤ 2^K → 0 < ε →
          ∀ᶠ N in atTop, Fine D η (dilate t U) ∧
            ∀ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h →
            ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (P : C → Finset (Coord n)) (f : Record X (side n) → ℝ),
              N = side n → side n = m+m → Band S A (β*scale t U) E D (2^K) →
              (∀ c, ((2:ℝ)^K)^2 * duration (S ∩ P c) (β*scale t U) ≤ 1) →
              (∀ T, f T ≤ 1) →
              (∀ T, 0 < f T → ∀ c, ¬(Prepared e δ F c S (A c) T K L h t U β η ∧
                ¬motionAt F c S (P c) (projected e S T))) →
              fullSample δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  let _ : Nonempty I := ⟨i⟩
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [sentry_field M (Fintype.card I) E hq] with K hk D η hD hη hη'
  obtain ⟨a,ha,h₁⟩ := large_field hd hM hk.1
  obtain ⟨b,hb,h₂⟩ := eventually_dilate (tune M K E (2^K) hD hη)
  obtain ⟨a',ha',h₂'⟩ := eventually_dilate (eventually_fine hD hη)
  refine ⟨min (min a b) a',lt_min (lt_min ha hb) ha',?_⟩
  intro t U μ β ht hU hc hμ hβ J X C B _ _ _ _ _ _ _ e δ F ε hs hF hw hB hε
  obtain ⟨hc₀,hc₃⟩ := lt_min_iff.mp hc
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc₀
  obtain ⟨h₃,h₄⟩ := h₁ t U ht hU hc₁
  have hf' := h₂' t U ht hU hc₃
  have ht' := h₂ t U ht hU hc₂
  have hy : 0 < η/dilate t U/(β*U/2) := by unfold dilate; positivity
  have hx := Wire.dt_zero.mul_const (β*U/2)
  rw [zero_mul] at hx
  have hx' := hx.mul_const (M:ℝ)
  rw [zero_mul] at hx'
  filter_upwards [sentry_mesh e i hs ht hU h₃ hμ hβ hF hw hM hk.1 h₄ hB (half_pos hε) hE hq hk.2,
    hx'.eventually (ge_mem_nhds hη),
    restrict_test (J := J) δ t μ i hU hβ hy (half_pos hε)] with N hu hx₂ hh
  refine ⟨hf',?_⟩
  intro L h hg n m S A P f hn he hA hP hf hp
  subst N
  have hn := physical_scale n ht hU β
  let Q (R : Tape n J) := ∀ c, ¬(Legible e δ F c (A c) R K L h (dt (side n)*(β*U/2)) η ∧
    ¬motionAt F c S (P c) R)
  have he' := hu n m S (lowerTime D (dilate t U)) η A P K L h
    (fun R => @ite ℝ (Q R) (Classical.propDecidable _) 1 0) rfl he hA.rim hA.length hA.cap
    (fun c => clock_guards hk.1 hB hn hg ht'.guard S (A c)) hP
    (fun c => clock_mesh ht' (hA.dis c) hA.length hB hn hg le_rfl hx₂ hη' (hA.floor c))
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num) (fun R h => by
      split at h
      · assumption
      exact (lt_irrefl _ h).elim)
  have hs' : ∀ T, 0 < f T → Sweep.lost T < η/dilate t U/(β*U/2) →
      Q (readout (shown e S) T) := by
    intro T ht'' hl c hg'
    exact hp T ht'' c ⟨⟨hg'.1,hg'.1.physical ht hU hβ hf' hg hη (hA.floor c),
      ((lt_div_iff₀ (by positivity : 0 < β*U/2)).mp hl).le⟩,hg'.2⟩
  apply (hh n rfl e S Q f hf hs').trans
  have hq' := add_le_add_left he' (ε/2)
  rw [add_assoc,add_halves] at hq'
  exact hq'

end AH.Census.Group
