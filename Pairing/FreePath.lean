module

public import Pairing.PathPrice
public import Pairing.FreeDrift
import Mathlib.Tactic.Linarith

/-! # Free-walk weight for simultaneous cuts of a prepared scan -/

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

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}
  {γ : ι → Stamp (side n) (Sweep.width X I) → X}
  {f f' : ι → Point X I (side n)}
local notation "M₀" => spacetime δ t U μ β i T
local notation "χ" => (fence (n := n) (I := I) Z k')
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m' k')
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜
local notation "T₃" => toggle (swept u w γ) T

def walkError (d k M K s : ℕ) (H η R z y x : ℝ) :=
  deletionError d k M K H η R z + 2*(innerError d K M H y x +
    (innerError d (K+k) M H y x + ((s:ℝ)/y^800)/2))

set_option maxHeartbeats 1600000 in
theorem Prepared.free_path
    (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hI : 1 ≤ Fintype.card I)
    (hη : 0 < η) (he : η ≤ 1/2) (hw : Group.width F M) (hd : Simple δ)
    (hf : Fine D₀ η Y) (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hp : fills S D) (hs : ∀ i, Straight (D i)) (hH : 0 ≤ H) (hS : Δ ≤ H)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*H)
    (p : Paths 𝒜 u m v)
    (hR : 0 ≤ R) (hm : Δ ≤ ((age I T (w,0):ℝ) - age I T (u,0))*b₀ + R)
    (hi : d₀ ≤ 3) (he₁ : side n = side m' * k') (hk : 0 < k')
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b') (hyb : b'^(Z₁+8) ≤ Y)
    (hw₀ : 1 ≤ τ₀/(side m':ℝ)) (he₀ : τ₀/(side m':ℝ) ≤ Y) (hd₀ : 300 ≤ a)
    (hdeep : deep δ T r₁ c₁ L a χ)
    (hb : perimeter m' k' M₀ r₁ c₁ ⊆ Z') (hB : Z'.Nonempty)
    (hobs : ∀ z ∈ Z', ¬hidden G (shadow G t U μ β Y i m' k' T) z)
    (hpos : ∀ T' : Record X (side n), 0 ≤ Records.mass U β T')
    (hγ : ∀ j a, follows (γ j) (𝒜 (v j a)))
    (hw₁ : ∀ j, (𝒜 (r₀ j)).enters.1 ≤ w ∧ w < (𝒜 (r₀ j)).leaves.1)
    (hW : ∀ x, swept u w γ x → χ x = 0)
    (cu : ClearCuts δ T 𝒜 V s₁ d₁)
    (hsize : ∀ j, (track T (s₁ j)).card + (track T (d₁ j)).card ≤ 4*L)
    (hs₁ : ∀ j, ∃ p, (s₁ j).pos p = f j)
    (hd₁ : ∀ j, ∃ p, (d₁ j).pos p = f' j)
    (hx : ∀ j, χ (f j) = 0) (hz : ∀ j, χ (f' j) = 0)
    (hD : ∀ j, length G (π₀ (f j)) (π₀ (f' j)) ≤ Z₁) :
    original δ t U μ β i T ≤
      (∏ j ∈ E₁, (pieces Λ 𝒜 j).volume^2) *
      Real.exp ((ν-2*d₀)*k₀*Δ +
        walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))) *
      forced δ t U μ β i f f' T₃ := by
  have hy' : 48*degree d₀ ≤ Y := by
    have hd' : (d₀:ℝ) ≤ 3 := by exact_mod_cast hi
    unfold degree
    linarith only [hd',hy]
  have ha : Scan e δ F c S D T K L h := ⟨hd,hp.1,g.clean.read⟩
  have hh : Tiled Φ₀ Λ 𝒜 := ha.tiled
  have hreg := ha.regular ht hU hβ hg g.loss hη he
    (small_parameters ht hU (dilate_spec ht hU) hn hv hy').2.1 (μ := μ)
  have h₀ := path_price G he₁ hk hi hd ht hβ hU hn hv hμ hy hbb hyb hw₀ he₀ hd₀ hg
    (loss_count hg g.loss (by linarith only [he])) hh hdeep hb hB hobs ha.isolated (ha.volume hw)
    hS ha.tile_size ha.move_count hreg (hpos _) p hγ hw₁ hW cu hsize hs₁ hd₁ hx hz hD
  have h₁ := g.free_drift ht hU hβ hn hv hμ hI hη he hw hd hf hy' hg hp hs hH hS hl hc p
    (fun j => (hw₁ j).2.le) hR hm
  rw [recover_toggle p hγ hw₁ hh] at h₁
  apply h₀.trans
  apply mul_le_mul_of_nonneg_right _ (forced_nn (hpos _))
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => sq_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold walkError
  rw [← add_assoc _ (deletionError ..)]
  exact add_le_add_left h₁ _

end AH.Census.Group
