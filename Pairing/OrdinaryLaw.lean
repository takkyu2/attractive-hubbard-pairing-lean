module

public import Pairing.MeshWindow
public import Pairing.RegionPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometric tail for simultaneous failures of the observable path criteria -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype B] [Nonempty B] (e : J ↪ X) (i : I) {δ : I → X} {F : J → C}
  {n : ℕ} {t U μ β ε r E D q η : ℝ} {M K : ℕ}

structure Band (S : Finset (Coord n)) (A : C → B → Bin n) (τ E D r : ℝ) : Prop where
  rim : (border S).card ≤ 2
  length : duration S τ ≤ E
  dis : ∀ c, Layout S (A c)
  floor : ∀ c b, D ≤ duration (A c b).indices τ
  cap : ∀ c b, r * duration (A c b).indices τ ≤ 2*E

def regularLaw (δ : I → X) (F : J → C) (t U μ β r E D q η ε : ℝ) (K : ℕ)
    (B : Type) [Fintype B] :=
  ∀ᶠ N in atTop, ∃ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h ∧
    ∀ (n m : ℕ) (S : Finset (Coord n)) (A : C → B → Bin n) (f : Tape n J → ℝ),
      N = side n → side n = m+m → Band S A (β*scale t U) E D r →
      (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ R, 0 < f R → ∀ c, ¬Legible e δ F c (A c) R K L h (dt N*(β*U/2)) η) →
      sample e S δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε

theorem geometric [Nonempty C] (hw : width F M) {S : Finset (Coord n)}
    (hc : (border S).card ≤ 2) (hE : 0 ≤ E) (hr : 0 < r) (hq : 0 < q)
    (hp : regionPrice M (Fintype.card I) E ≤ r*(q/64))
    (δ : I → X) (t U μ β : ℝ) :
    (2*Z δ t U μ β) * (2*(r⁻¹)^Fintype.card C *
      ceilingCost S E (Fintype.card I) M J) ≤ Z δ t U μ β * q^Fintype.card C := by
  have hz := (Z_pos δ t U μ β).le
  rw [mul_assoc 2 ((r⁻¹)^_)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (small_price hw hc hE hr hp) (by norm_num)) (by positivity)).trans
  rw [div_pow]
  have hh : (64:ℝ) ≤ 64 ^ Fintype.card C :=
    le_self_pow₀ (by norm_num) (Nat.ne_of_gt Fintype.card_pos)
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (pow_pos hq (Fintype.card C)).le (by norm_num) hh) hz
  linarith only [he]

theorem ordinary_law [Nonempty C] (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hb : (Fintype.card B:ℝ) ≤ r) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (hk : r ≤ 2^K) (hE : 0 ≤ E) (hq : 0 < q)
    (hp : regionPrice M (Fintype.card I) (6*E+1) ≤ r*(q/64))
    (ht' : Tuning M K E D η r (dilate t U)) :
    regularLaw e i δ F t U μ β r E D q η ε K B := by
  have hx := Wire.dt_zero.mul_const (β*U/2)
  rw [zero_mul] at hx
  have hx' := hx.mul_const (M:ℝ)
  rw [zero_mul] at hx'
  have hy : 0 < dilate t U := Real.exp_pos _
  filter_upwards [legible_bound e i hs ht hU hcold hμ hβ hF hw hm hr hg hb hε,
    hx.eventually (ge_mem_nhds (by positivity : 0 < 1/dilate t U)),
    hx'.eventually (ge_mem_nhds hη),eventually_gt_atTop 0] with N hh hx₁ hx₂ hN
  obtain ⟨L,h,hg'⟩ := gap_scales (by unfold dt; positivity) ht'.large hx₁
  refine ⟨L,h,hg',?_⟩
  intro n m S A f hn he hA hf₁ hf₂ hf
  subst N
  have hn := physical_scale n ht hU β
  refine (hh n m S (6*E+1) (lowerTime D (dilate t U)) η A K L h f rfl he
    (by linarith [hA.length]) ?_ ?_ hf₁ hf₂ hf).trans
    (add_le_add (geometric hw hA.rim (by positivity) (by linarith) hq hp δ t U μ β) le_rfl)
  · intro c b
    rw [inter_eq_right.mpr ((hA.dis c).sub b)]
    linarith only [hA.length,hA.cap c b,clock_guards hr hb hn hg' ht'.guard S (A c)]
  exact fun c => clock_mesh ht' (hA.dis c) hA.length hb hn hg' hk hx₂ hη' (hA.floor c)

end AH.Census.Group
