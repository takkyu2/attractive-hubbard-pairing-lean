module

public import Pairing.FogTail
public import Pairing.ParcelSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Observable defects on all subfamilies with no independence assumption -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Records Spectral Filter Topology Panel

variable {X I C : Type} [AddCommGroup X] [Fintype I] {δ : I → X} {n l m k : ℕ}
  {g : Grid δ (side l)} {Ω : Finset (Bond m X)}
  {V : Finset (Label m X)} {D : C → Finset (Label m X)} {r : C → ℕ}

open AH.Census.Group.Parcel
variable [Fintype X] {t U μ β : ℝ} (i : I) {A : ℕ} {b q : ℝ}

theorem fog_joint (g : Grid δ (side l)) (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U)
    (hw : (A:ℝ) * (65536 / b^5) ≤ 1) (hq : 4*Real.exp 1/b ≤ q) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∀ (D : C → Finset (Label m X)) (r : C → ℕ),
        spaced g D r → (∀ c, (D c).card ≤ A) → (∀ c, 0 < r c) →
        joint (original δ t U μ β i) (2*Z δ t U μ β) q r
          (fun T c => fog g (shadow (n := n) g t U μ β b i m k T) (D c) (r c)) := by
  filter_upwards [shadow_length g i hs hd ht hU hμ hβ hb hc ha] with N h n k j hn he he' hk
    D r hs' hD hr
  intro s h₀ E hf
  let _ : Nonempty s := h₀.to_subtype
  let D' : s → Finset (Label m X) := fun j => D j.val
  let r' : s → ℕ := fun j => r j.val
  have hsp : spaced g D' r' :=
    fun c d hh => hs' c.val d.val (Subtype.val_injective.ne hh)
  have hu := h n k j hn he he' hk (univ.biUnion D') _ E fun T hT =>
    fog_sum (r := r') hsp fun c => hf T hT c.val c.property
  have hz := Z_pos δ t U μ β
  have hq₀ : 0 < q := (show 0 < 4*Real.exp 1/b from by
    have := show 0 < b from by linarith
    positivity).trans_le hq
  have ht' := hu.trans (fog_cost hz.le (by linarith)
    (fun c => hD c.val) (fun c => hr c.val) hw hq)
  have heq : ∑ c, r' c = ∑ c ∈ s, r c := sum_attach s r
  rw [heq] at ht'
  refine le_trans ?_ (ht'.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hz.le (by norm_num : (1:ℝ) ≤ 2)) (by positivity)))
  exact sum_le_sum fun T _ => by
    rw [original,grid_value,probMass]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

end AH.Sweep.Beacon
