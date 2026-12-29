module

public import Pairing.VisitBound
public import Pairing.GapLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Averaging the inverse at the diagonal gate of each free step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

local notation "Γ" => spatial g i
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "W₀" => envelope (length (m := m) g) b
local notation "W₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}
variable {x y : Label m X} {z : Coord m} {w : Point X I (side n)}
  {c d : Fin (side n)} {s s' : Stamp (side n) (width X I)} {p : X}
local notation "B" => spanTime X I
local notation "ℓ" => edgeMeasure (tail δ) t β k T
local notation "r₀" => edgeMeasure (head δ) t β k T
local notation "u₀" => (dt (side n)*(β*t))
local notation "𝒬" => (fun u : Point X I (side n) => ∑ w, r₀ x w * Q₀ w u)
local notation "a₀" => (β*t/(side m:ℝ))

variable {D : ℝ}

theorem clearance_scale (he : side n = side m*k) (hk : 0 < k)
    (hD : 1 ≤ D) (ha : 1 ≤ a₀) (y z : Coord m) :
    2*clearance k D y z < k ∧
    1 ≤ (clearance k D y z + 1:ℕ) * u₀ * (4*D*2^rad (z-y)) := by
  have hD' := zero_lt_one.trans_le hD
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have hw : 4 ≤ 4*D*2^rad (z-y) :=
    le_trans (by linarith : 4 ≤ 4*D) (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num)))
  have hn : 0 < (k:ℝ) := by positivity
  let d := clearance k D y z
  have hl : (d:ℝ) ≤ (k:ℝ)/4 :=
    (Nat.floor_le (by positivity : 0 ≤ (k:ℝ)/(4*D*2^rad (z-y)))).trans
      (div_le_div_of_nonneg_left hn.le (by norm_num) hw)
  have hg := (div_lt_iff₀ (by positivity :
      0 < 4*D*2^rad (z-y))).mp (Nat.lt_floor_add_one ((k:ℝ)/(4*D*2^rad (z-y))))
  constructor
  · change 2*d < k
    exact_mod_cast (show 2*(d:ℝ) < k by linarith)
  refine ha.trans ?_
  rw [Nat.cast_succ (clearance k D y z),mul_right_comm _ u₀]
  have ht : (k:ℝ)*u₀ = a₀ := by rw [dt,he,Nat.cast_mul]; field_simp
  conv_lhs => rw [← ht]
  exact mul_le_mul_of_nonneg_right hg.le (nonneg_of_mul_nonneg_right
    (ht.symm ▸ zero_le_one.trans ha) hn)

theorem InverseBound.average (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (ht : 0 < t) (hβ : 0 < β) (hb : 2 ≤ b) (hx : valid₀ x)
    (h : ∀ j, c ≤ j → j ≤ d → j ∈ band n k z ∧ T j = none) {o : ℕ}
    (ho : c.val+o = d.val) {r : ℝ}
    (h₂ : 1 ≤ ((o+1:ℕ):ℝ) * u₀ * r) (p : X) :
    ∃ s, B c d s ∧ 𝒬 (s,p) ≤ A₉ * r := by
  let a : Fin (o+1) → Fin (side n) := fun j => ⟨c.val+j.val,by omega⟩
  have ha (j) : (a j).val = c.val+j.val := rfl
  have hj (j) : c ≤ a j ∧ a j ≤ d := by have := ha j; omega
  let l : Index X I := Sum.inr p
  let φ (j) : Point X I (side n) := (gateSlot (a j) l,p)
  have hi : Function.Injective φ := by
    intro u v he
    have hh := (gate_inj.mp (show gateSlot (a u) l = gateSlot (a v) l from
      congrArg Prod.fst he)).1
    have he' := congrArg Fin.val hh
    rw [ha,ha] at he'
    exact Fin.ext (Nat.add_left_cancel he')
  have hm (j) : ℓ (z,p) (φ j) = u₀ := by
    obtain ⟨hj,hj'⟩ := h _ (hj j).1 (hj j).2
    unfold edgeMeasure
    exact ite_eq_left ⟨l,a j,hj,hj',rfl,rfl⟩
  have hn (u) : 0 ≤ ℓ (z,p) u * 𝒬 u :=
    mul_nonneg ((edgeMeasure_contact ht hβ _ _).nn _) (sum_nonneg fun w _ =>
      mul_nonneg ((edgeMeasure_contact ht hβ _ _).nn _)
        (((Γ).lift_nn _ _ (M₀)⁻¹).pos _ _))
  have hh := (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image φ))
    (fun u _ _ => hn u)).trans (hv.basic_pair g hb hx (z,p))
  rw [sum_image hi.injOn] at hh
  by_contra! h'
  have h₃ : ∀ j, u₀ * (A₉ * r) < ℓ (z,p) (φ j) * 𝒬 (φ j) := by
    intro j
    rw [hm]
    exact mul_lt_mul_of_pos_left (h' _ (contains_stamp (hj j).1 (hj j).2 (band_gate _ l)))
      (by unfold dt side; positivity)
  have he := (sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h₃ j)).trans_le hh
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hp : 0 ≤ A₉ := hv.nonneg
  linarith only [he,mul_le_mul_of_nonneg_left h₂ hp]

end AH.Sweep.Beacon
