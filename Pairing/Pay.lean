module

public import Pairing.SlicePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of an arbitrary closed partial assignment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
variable {n m : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Pins n X W} {δ : I → X} {A B : Op X} {t U μ h a b z : ℝ}
  {F : Finset (Edge n X I W)} {ω : History n X I}

omit [Fintype W] in
theorem unforced_slice (k : Coord n) (hu : ¬ forced F k) :
    cutSlice F r A B δ t U μ h k = mask (marked F (k-1)) * raw r A B δ t U μ h k *
      mask (marked F k) := by
  have he (l : Label X I) : allowed F k l := fun x j hj => False.elim (hu ⟨x,j,hj⟩)
  simp only [cutSlice,ite_eq_left (he _),slice_sum]

variable (hw : F ⊆ sel ω)
include hw
theorem forced_slice (k : Coord n) (x : X) (j : Move I) (hx : sideway (k,x) j ∈ F) :
    cutSlice F r A B δ t U μ h k = mask (marked F (k-1)) *
      slice r A B δ t U μ h k (some (x,j)) * mask (marked F k) := by
  have he : allowed F k (some (x,j)) := by
    intro y l hy
    rw [unique_move hw k x j hx hy]
  rw [cutSlice,sum_eq_single_of_mem (some (x,j)) (mem_univ _),ite_eq_left he]
  intro l _ hl
  exact ite_eq_right fun hu => hl (hu _ _ hx)

theorem forced_times (k : Coord n) (hu : forced F k) (hr : Rule r δ ω.2 ω.1) :
    k ≠ r.first ∧ k ≠ r.last := by
  obtain ⟨x,j,hj⟩ := hu
  have he := (sel_side ω k x j (W := W)).mp (hw hj)
  constructor
  · rintro rfl; rw [hr.init] at he; contradiction
  rintro rfl; rw [hr.fin] at he; contradiction

variable (e : Insertions r A B) (hω : weight r A B δ t U μ h ω ≠ 0)
  (hc : tips (net r.rays δ) F = ∅) (hs : Simple δ)
  (hb : 0 < h*t) (hv : ∀ M : Sites X, 1/2 ≤ verticalPrice a M)
  (hz : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
  (hp : ∀ M : Sites X, Priced m z (verticalPrice a M)
    (mask M * stepM (H δ t U μ) h * mask M))
include e hω hc hs hb hv hz hp
theorem pay (k : Coord n) :
    Priced m z (toll r F a (h*t) k) (cutSlice F r A B δ t U μ h k) := by
  have hr := rules e hω
  have hm := hv (marked F k)
  by_cases hu : forced F k
  · obtain ⟨hf,hl⟩ := forced_times hw k hu hr
    rw [toll,ite_eq_left hu,ite_eq_right hf,ite_eq_right hl,mul_one,mul_one]
    obtain ⟨x,j,hx⟩ := hu
    rw [forced_slice hw k x j hx,slice,ite_eq_right hf,ite_eq_right hl,gate,
      Matrix.mul_smul,Matrix.smul_mul]
    apply priced_small (by unfold verticalPrice; positivity) hz
    apply (((mask_bound _).unit_mul (jump_bound ..) |>.unit_mul (mask_bound _)).smul hb.le).mono
    nlinarith only [mul_le_mul_of_nonneg_right hm hb.le]
  rw [unforced_slice k hu,toll,ite_eq_right hu,mul_one,raw]
  by_cases hf : k = r.first
  · have hl : k ≠ r.last := hf ▸ r.sep
    rw [ite_eq_left hf,ite_eq_right hl,mul_one,ite_eq_left hf]
    apply priced_small (by unfold verticalPrice; positivity) hz
    exact (((mask_bound _).unit_mul e.left).unit_mul (mask_bound _)).mono (by linarith only [hm])
  rw [ite_eq_right hf,mul_one,ite_eq_right hf]
  by_cases hl : k = r.last
  · rw [ite_eq_left hl,ite_eq_left hl]
    apply priced_small (by unfold verticalPrice; positivity) hz
    exact (((mask_bound _).unit_mul e.right).unit_mul (mask_bound _)).mono (by linarith only [hm])
  rw [ite_eq_right hl,mul_one,ite_eq_right hl,marks_eq (traffic hr hs) hw hc (fun _ => hf) (fun _ => hl) hu]
  exact hp _

theorem closed_cost (hn : side n = m+m) (hm : 0 < m) :
    |partialSum (sel (W := W)) (weight r A B δ t U μ h) F| ≤ 16*z * ∏ i ∈ F, cost a (h*t) i := by
  rw [restricted_sum]
  have he := priced_cycle hn hm (toll_nn r F a (h*t) hb.le) (pay hw e hω hc hs hb hv hz hp)
  rw [toll_prod r a (h*t) hw] at he
  exact he.trans_eq (by ring)

end AH.Wire
