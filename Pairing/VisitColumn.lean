module

public import Pairing.VisitCost
public import Pairing.LiftedContact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Variation of one weighted inverse entry in a free run -/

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
local notation "H₀" => expense t β b m
variable {x y : Label m X} {z : Coord m} {w : Point X I (side n)}
  {c d : Fin (side n)} {s s' : Stamp (side n) (width X I)} {p : X}
local notation "B" => spanTime X I
local notation "ℓ" => edgeMeasure (tail δ) t β k T
local notation "r₀" => edgeMeasure (head δ) t β k T
local notation "u₀" => (dt (side n)*(β*t))

theorem visit_line (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (h : ∀ j, c ≤ j → j ≤ d → j ∈ band n k z)
    (hs : B c d s) (w : Point X I (side n)) (p : X) :
    |((M₀)⁻¹*Λ) w (s,p)| * (2:ℝ)^separation g w.2 p ≤
      2 * ∑ q : X, ℓ (z,q) (s,q) * Q₀ w (s,q) := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  have hn (q : X) (_ : q ∈ univ) : 0 ≤ 2*(ℓ (z,q) (s,q) * Q₀ w (s,q)) :=
    mul_nonneg (by norm_num) (mul_nonneg ((edgeMeasure_contact ht hβ _ _).nn _)
      (((Γ).lift_nn _ _ (M₀)⁻¹).pos _ _))
  by_cases he : ∃ u, Λ u (s,p) ≠ 0
  · obtain ⟨u,hu⟩ := he
    obtain ⟨j,hj,hq,hp,_⟩ := entry_exact hu
    obtain ⟨v,hv,hs'⟩ := (serviced I T).mp hj
    have hu' : u.1 = s := (timed δ t U μ β T).localTime _ _ hu |>.1
    have hv' := hs'.trans hu'
    have ha := band_gate v j
    rw [hv'] at ha
    have hb := between_stages hs ha.1 ha.2
    have hx : u = (s,u.2) := Prod.ext hu' rfl
    have hm : ℓ (z,u.2) (s,u.2) = u₀ :=
      ite_eq_left (show ∃ j v, v ∈ band n k z ∧ T v = none ∧
        (s,u.2) = (gateSlot v j,tail δ j) ∧ tail δ j = u.2 from
          ⟨j,v,h v hb.1 hb.2,hv,Prod.ext hv'.symm hq,hq.symm⟩)
    have hq' : (2:ℝ)^separation g w.2 p ≤ 2^separation g w.2 u.2 * 2 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (space_lip g w.2 _ _ (near_pulse (L := 0) hu).1.flip)
    refine le_trans ?_ (single_le_sum hn (mem_univ u.2))
    rw [sum_eq_single_of_mem u (mem_univ _) (by
      intro r _ hr
      rw [show Λ r (s,p) = 0 from Classical.by_contradiction fun h' =>
        hr ((timed δ t U μ β T).single _ _ _ _ h' hu
          (((timed δ t U μ β T).localTime _ _ h').1.trans hu'.symm)).1,mul_zero]),
      hm,← hx,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (entry_bound ht hβ hμ u (s,p))
      (abs_nonneg _)) hq' (by positivity) (by unfold dt; positivity)).trans_eq ?_
    simp only [Flux.Gauge.lift,Matrix.of_apply,spatial]
    ring
  push Not at he
  simp only [he,mul_zero,sum_const_zero,abs_zero,zero_mul]
  exact sum_nonneg hn

theorem visit_step (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hM : (M₀).det ≠ 0)
    (h : ∀ j, c ≤ j → j ≤ d → j ∈ band n k z ∧ T j = none)
    (hs : B c d s) (hs' : B c d s') (he : s.val+1 = s'.val)
    (w : Point X I (side n)) (p : X) :
    |Q₀ w (s',p) - Q₀ w (s,p)| ≤ (if w.1 = s' then 1 else 0) +
      2 * ∑ q : X, ℓ (z,q) (s',q) * Q₀ w (s',q) := by
  have hf := fun j hj hj' => (h j hj hj').2
  change |(|(M₀)⁻¹ w (s',p)|)*(2:ℝ)^separation g w.2 p -
    |(M₀)⁻¹ w (s,p)| * (2:ℝ)^separation g w.2 p| ≤ _
  rw [← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^separation g w.2 p)]
  have ht' := abs_abs_sub_abs_le ((M₀)⁻¹ w (s',p)) ((M₀)⁻¹ w (s,p))
  rw [Clock.backward_jump he (between_free hf hs) (between_free hf hs')
    (split_spacetime ..) hM] at ht'
  refine (mul_le_mul_of_nonneg_right (ht'.trans (abs_sub _ _))
    (by positivity : 0 ≤ (2:ℝ)^separation g w.2 p)).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (visit_line g ht hβ hμ (fun j hj hj' => (h j hj hj').1) hs' w p)
  rw [Matrix.one_apply]
  split
  · rename_i hw; simp [hw,separation_self]
  simp only [abs_zero,zero_mul]
  split <;> norm_num

end AH.Sweep.Beacon
