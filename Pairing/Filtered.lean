module

public import Pairing.EnergyFilter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-! # Spectral filtering preserves bounds on both a test and its energy commutator -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T U A B C : SqR ι} {β r s : ℝ}

def screen (U B : SqR ι) (f g : ι → ℝ) := spectral U f * B * spectral U g

omit [Nonempty ι] in
theorem screen_t (U B : SqR ι) (f g : ι → ℝ) :
    (screen U B f g)ᵀ = screen U Bᵀ g f := by
  simp only [screen,transpose_mul,spectral_sym,mul_assoc]

theorem screen_acts (ht : T.IsSymm) (hu : Uᵀ * U = 1) {f g : ι → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ j, |g j| ≤ 1) (hb : Bound B r) (hr : 0 ≤ r) :
    Acts T β (screen U B f g) r := by
  have h := (spectral_contraction (β := β) ht hu hf).mul zero_le_one (from_bound ht hb hr)
  simpa only [screen,mul_one,one_mul] using
    h.mul (by positivity) (spectral_contraction ht hu hg)

omit [Nonempty ι] in
theorem screen_ad (hu : Uᵀ * U = 1) {E : ι → ℝ} (ht : T = U * diagonal E * Uᵀ)
    (f g : ι → ℝ) (B : SqR ι) : ad T (screen U B f g) = screen U (ad T B) f g := by
  unfold screen ad
  rw [Matrix.mul_sub,Matrix.sub_mul]
  simp only [← mul_assoc]
  rw [(spectral_comm hu ht f).eq,mul_assoc _ (spectral U g) T,
    ← (spectral_comm hu ht g).eq,← mul_assoc]

omit [Nonempty ι] in
theorem screen_entries (hu : Uᵀ * U = 1) (B : SqR ι) (f g : ι → ℝ) (j i : ι) :
    (Uᵀ * (screen U B f g)ᵀ * U) j i = g j * (Uᵀ * Bᵀ * U) j i * f i := by
  rw [screen_t,screen,spectral,spectral]
  have he : Uᵀ * (U * diagonal g * Uᵀ * Bᵀ * (U * diagonal f * Uᵀ)) * U =
      diagonal g * (Uᵀ * Bᵀ * U) * diagonal f := by
    rw [mul_assoc _ _ U,mul_assoc (U * diagonal g * Uᵀ * Bᵀ),mul_assoc _ Uᵀ U,hu,mul_one]
    simp only [← mul_assoc,hu,one_mul]
  rw [he,mul_diagonal,diagonal_mul]

structure Guarded (T : SqR ι) (β : ℝ) (B : SqR ι) (r s : ℝ) : Prop where
  act : Acts T β B r
  rev : Acts T β Bᵀ r
  diff : Acts T β (ad T Bᵀ) s

theorem filtered_guard (ht : T.IsSymm) (hu : Uᵀ * U = 1)
    {E : ι → ℝ} (he : T = U * diagonal E * Uᵀ)
    {f g : ι → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : Bound B r) (hc : Bound (ad T B) s) :
    Guarded T β (screen U B f g) r s := by
  refine ⟨screen_acts ht hu hf hg hb hr,?_,?_⟩
  · rw [screen_t]
    exact screen_acts ht hu hg hf hb.transp hr
  rw [screen_t,screen_ad hu he]
  have hh := hc.transp.neg
  rw [ad_transpose _ ht.eq,neg_neg] at hh
  exact screen_acts ht hu hg hf hh hs

end AH.GibbsTrace
