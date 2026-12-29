module

public import Pairing.IsolateCut
public import Pairing.DistributedCuts
public import Pairing.EndpointRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Cancellation of the exterior and retained amplitudes for a simultaneous erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Wick.Clock.ArrayCore Census Census.Group


variable {n m l k L a : ℕ}
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T T' : Record X (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
  {σ κ : Type} [Fintype σ] [Fintype κ] [LinearOrder σ]
  {S B : Finset (Label m X)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X}
  {V : Finset σ} {s d : κ → Strip X I (side n)}
  {f h : κ → Point X I (side n)}
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T
local notation "M₂" => spacetime δ t U μ β i T'
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "C" => Clock.Rewire.blocks A ℛ₂ V s d
local notation "χ" => (fence (n := n) (I := I) S k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

private theorem log_pair {x y p a b c d z ε η : ℝ} (hp : |p-a-c| ≤ ε)
    (hx : |y-(b+d+(x-p))| ≤ η) (he : a-b=z) :
    |(x-y)-(z+(c-d))| ≤ ε+η := by
  rw [abs_le] at hp hx ⊢
  constructor <;> linarith only [hp,hx,he]

def innerError (d K M : ℕ) (H y x : ℝ) :=
  accuracy d K M H y + M * H * degree d * x


variable (he : side n = side m * k) (hk : 0 < k)
include he hk

set_option maxHeartbeats 1400000 in
theorem cut_ratio {K M r D : ℕ} {ν H : ℝ} {R : Finset (Coord n)}
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ)
    (ht : 0 < t) (hβ : 0 < β) (hu : 0 < U)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b) (hyb : b^(D+8) ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L)
    (hh : Tiled (finePins I T) Λ A)
    (hp : deep δ T r₁ c₁ L a χ)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hi : isolated δ T A) (hw' : (spread I T A univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hl : ∀ j, (foot I T (A j)).card ≤ 4*L)
    (hq : (univ.filter fun j => (pieces Λ A j).charged).card ≤ K)
    (hreg : ∀ j, Clock.Piece.regular (Y^51) (pieces Λ A j))
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (w : Clock.Rewire A ℛ₂ V s d) (cu : ClearCuts δ T A V s d)
    (hsize : ∀ j, (track T (s j)).card + (track T (d j)).card ≤ 4*L)
    (hs : ∀ j, ∃ p, (s j).pos p = f j)
    (hd' : ∀ j, ∃ p, (d j).pos p = h j)
    (hx : ∀ j, χ (f j) = 0) (hz : ∀ j, χ (h j) = 0)
    (hD : ∀ j, length g (π₀ (f j)) (π₀ (h j)) ≤ D) :
    (Clock.force M₂ f h).det ≠ 0 ∧
    |(Real.log (M₀).det - Real.log (Clock.force M₂ f h).det) -
      ((∑ z ∈ (univ.filter fun z => (pieces Λ A z).charged) \ V, Real.log (pieces Λ A z).volume) +
        (mainCost δ t U μ β T A - mainCost δ t U μ β T' C))| ≤
      innerError d₀ K M H Y (dt (side n) * (β*U/2)) +
        (innerError d₀ (K + Fintype.card κ) M H Y (dt (side n) * (β*U/2)) +
          ((B.card:ℝ)/Y^800)/2) := by
  let _ : LinearOrder (Clock.Rewire.Part A ℛ₂ V κ) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hdeg : 48*degree d₀ ≤ Y := by
    have hI' : (d₀ : ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree
    linarith
  have hb₁ : 1 ≤ b := by linarith
  have hb₂ : b ≤ Y :=
    (show b ≤ b^(D+8) by simpa using pow_le_pow_right₀ hb₁ (show 1 ≤ D+8 by omega)).trans hyb
  have hL := band_room ht hu hy hw he hk hgap
  have hg := localization hh hsim hi ht hu hβ hn hv hμ hdeg hgap hl (fun _ => hreg) i
  have hr₀ := (small_parameters ht hu (dilate_spec ht hu) hn hv hdeg)
  have hμ' := (le_mul_of_one_le_right (abs_nonneg _) hr₀.1).trans hr₀.2.2.2
  rw [← hμ] at hμ'
  obtain ⟨ha,ha'⟩ := direct_bound (a := i) rfl ht hu hβ hμ' hsim hh hw' hS
    (quantitative rfl hh hsim hi ht hu hβ hn hv hμ hdeg hw' hS hgap hl hq (fun _ => hreg) i)
  have hh' : Tiled ℛ₂ Λ₂ C := w.tiled hh
  obtain ⟨hr,hc,hp'⟩ := retile hh hh' hp hd he' w.same
  have gs := cu.vacancies (t := t) (U := U) (μ := μ) (β := β) hd w hs hd'
  have hi' := cu.isolated hd hi
  have hl' := cut_size (V := V) hl hsize hd
  have hq' := cut_count w hd hq
  have gq := cut_regular (s := s) (d := d) (V := V) hd hreg
  have eq : occupiedSteps T = occupiedSteps T' := by
    ext z
    simp only [occupiedSteps,mem_filter,ne_eq,hd.empty]
  have gS := short_from_endpoints g gs hL (eq ▸ hT) hh' hl' gq hD hb₁ hyb
  rw [same_spread hd w.same] at hw'
  obtain ⟨hz',hw₂⟩ := distributed g he hk hI hsim ht hβ hu hn hv hμ hy hbb hb₂ hw he₀ hd₀
    hgap hT hh hh' hp hp' hr hc hg hd he' ha hb hB hobs hi' hw' hS hl' hq' hx hz gs gq gS
  refine ⟨hz',log_pair ha' hw₂ ?_⟩
  convert cut_price (δ := δ) (t := t) (U := U) (μ := μ) (β := β) w hd using 1
  · congr 5
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_sdiff,mem_filter]

end AH.Sweep.Beacon
