module

public import Pairing.VisitingSites
public import Pairing.ScanEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The chemical and contact costs give the escape rate of a free continuous-time walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u w : Stamp (side n) (Sweep.width X I)}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (duration S τ₀)
local notation "l₀" => Paths.start v
local notation "r₀" => Paths.finish v
local notation "V" => retained (I := I) (N := side n) 𝒜 E₁
local notation "W" => marks 𝒜 E₁ r₀
local notation "s₁" => lastSpan 𝒜 r₀
local notation "d₁" => firstSpan 𝒜 l₀
local notation "T₂" => toggle W T
local notation "C₁" => Rewire.blocks 𝒜 (finePins I T₂) V s₁ d₁

/-- R is the uncovered time between the band ends and the two sections,
including the inactive stages. The argument z is the exchange time of L stages. -/
def deletionError (d k M K : ℕ) (H η R z : ℝ) :=
  4*d*(k*R+8*K*z) + 10*d*η*k*H + 2*d*(1+5*η)*M*(K*(2*H/2^K))

private theorem algebra {d k M K : ℕ} {R z H η ν dur a b : ℝ}
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hd : 1 ≤ d) (hη : 0 ≤ η) (hH : dur ≤ H)
    (hR : 0 ≤ R) (hz : 0 ≤ z)
    (ha : (k:ℝ)*dur ≤ a+(k*R+8*K*z))
    (hb : b ≤ (2*(d:ℝ)*(1+5*η)) * (k*dur+M*(K*(2*H/2^K)))) :
    (ν-4*d)*a + b ≤ (ν-2*d)*k*dur + deletionError d k M K H η R z := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hc : ν-4*d ≤ 0 := by linarith only [hv,hd']
  unfold deletionError
  linarith only [mul_le_mul_of_nonpos_left ha hc,hb,
    mul_nonneg hn (by positivity : 0 ≤ (k:ℝ)*R+8*K*z),
    mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 10*(d:ℝ)*η*k)]

set_option maxHeartbeats 800000 in
theorem Prepared.free_drift
    (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hI : 1 ≤ Fintype.card I)
    (hη : 0 < η) (he : η ≤ 1/2) (hw : Group.width F M) (hd : Simple δ)
    (hf : Fine D₀ η Y) (hy : 48*degree d₀ ≤ Y) (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hp : fills S D) (hs : ∀ i, Straight (D i)) (hH : 0 ≤ H) (hS : Δ ≤ H)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*H)
    (p : Paths 𝒜 u m v) (h₁ : ∀ i, w ≤ (𝒜 (r₀ i)).leaves.1)
    (hR : 0 ≤ R) (hm : Δ ≤ ((age I T (w,0):ℝ) - age I T (u,0))*b₀ + R) :
    2*(mainCost δ t U μ β T 𝒜 - mainCost δ t U μ β T₂ C₁) ≤
      (ν-2*d₀)*k₀*Δ + deletionError d₀ k₀ M K H η R (L*b₀) := by
  have ha : Scan e δ F c S D T K L h := ⟨hd,hp.1,g.clean.read⟩
  have hh : Tiled Φ₀ Λ 𝒜 := ha.tiled
  have hreg := ha.regular ht hU hβ hg g.loss hη he
    (small_parameters ht hU (dilate_spec ht hU) hn hv hy).2.1 (μ := μ)
  have hτ : 0 ≤ τ₀ := by unfold scale; positivity
  have hz : 0 ≤ b₀ := by unfold dt; positivity
  have hId : 1 ≤ (d₀:ℝ) := by exact_mod_cast hI
  have hd₁ : ν-4*d₀ ≤ 0 := by linarith only [hId,hv]
  have hμ₁ : μ+U/2 ≤ 0 := by
    rw [hμ,chem,neg_div,neg_add_eq_sub,sub_add_cancel]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hd₁ (by unfold scale; positivity)) (by norm_num)
  have h₀ := static_bound hh (p.strands hh) hβ.le hμ₁
  have hf₀ : 2 * (dt (side n)*β*(μ+U/2)) = (ν-4*d₀)*b₀ := by rw [hμ,chem]; ring
  rw [hf₀,mul_assoc (ν-4*d₀)] at h₀
  apply h₀.trans
  apply algebra hn hv hI hη.le hS hR (mul_nonneg (Nat.cast_nonneg _) hz)
  · have htime := path_time p hh h₁ ha.tile_size hreg ha.move_count
    linarith only [mul_le_mul_of_nonneg_right htime hz,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k₀)]
  exact (g.contact_bound ht hU hβ hη hd hf hg (visitedBy_spec E₁) hp hs hl).trans
    (mul_le_mul_of_nonneg_left
      (visitedBy_time p hw hp hs g.clean.read.count hτ hH hc) (by positivity))

end AH.Census.Group
