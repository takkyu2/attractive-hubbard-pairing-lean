module

public import Pairing.SmoothPatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A smooth local bound in a nonuniform Gibbs state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Effective Tensor Copy Block Walk Spectral

private theorem local_budget {E N G F Z u V B ν : ℝ} (hb : 2 ≤ ν*B) (hv : 0 < ν)
    (he : 0 ≤ E) (hn : 0 ≤ N) (hw : 0 ≤ V)
    (hu : u ≤ ν^2*V) (hz : Z ≤ 1027*V/(1/ν))
    (hf : E-G + -3*ν*N ≤ F)
    (hc : B*F ≤ Z + (1/ν*E + N) + B*u) :
    E ≤ 8*ν*N + 2*G + 1030*ν^2*V := by
  have hbp : 0 < B := pos_of_mul_pos_right (by linarith only [hb] : 0 < ν*B) hv.le
  have h₁ : 1/ν*E ≤ B/2*E := by
    apply mul_le_mul_of_nonneg_right _ he
    rw [div_le_iff₀ hv]; linarith only [hb]
  have h₂ : N ≤ B/2*ν*N := by
    linarith only [mul_le_mul_of_nonneg_right hb hn]
  rw [one_div,div_inv_eq_mul] at hz
  have h₃ : Z ≤ B/2*(1027*ν^2*V) := by
    linarith only [hz,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ν*V)]
  apply le_of_mul_le_mul_left _ hbp
  linarith only [h₁,h₂,h₃,hc,mul_le_mul_of_nonneg_left hu hbp.le,
    mul_le_mul_of_nonneg_left hf hbp.le,show 0 ≤ B*(ν*N+ν^2*V) by positivity]

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] [Fintype I]
  {δ : I → X} {ε : I → Y} {f : Y → X} {p q g : X → ℝ}
  {A : Op X} {ν t U β : ℝ} {w : Arc X I → ℝ} {a : X → ℝ}

def toll (ε : I → Y) (ν : ℝ) :=
  (resolve _ (reference_symm ε (1/ν))).fee (Fintype.card Y)

omit [AddCommGroup X] [AddCommGroup Y] in
theorem content_nn (ha : A.IsSymm) (β : ℝ) (f : Y → X) (p : X → ℝ) :
    0 ≤ ev A β (content f p) := by
  simp only [content,ev_sum,ev_smul]
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ev_square ha β _)

local notation "T" => deformed δ t U w a
local notation "D" => effective δ w a

theorem cell_budget {L : ℕ} [NeZero L]
    (h : SmoothPatch δ ε f p q g) (hδ : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Mild ν w a) (hc : Region t U ν β)
    (hy : Grid ε L) (hL : Real.sqrt (1/ν) ≤ L)
    (hu : toll ε ν * (t/U) ≤ ν^2 * Fintype.card Y) :
    ev T β (expense ε f p) ≤ 8*ν*ev T β (content f p) +
      2*(2*Fintype.card I * (∑ x, g x * pop T β x)) + 1030*ν^2*Fintype.card Y := by
  have hi : Fintype.card I ≤ 3 := by omega
  have ht := deformed_symm δ t U w a hw.rev_eq
  obtain ⟨C,hC⟩ := divide h.inj h.unit (fun x hx => (h.out x hx).2)
  have hs := reference_symm ε (1/ν)
  have hh := variation δ hd hw.toAdmissible hc hδ hC.toPassive hs (resolve _ hs)
  have eq : Cᵀ * right (Fock X) (Fock Y) (reference ε (1/ν) 1 (1/ν)) * C =
      (1/ν) • expense ε f p + content f p := back_reference hC ..
  rw [eq,ev_add,ev_smul,card_image_of_injective _ h.inj,card_univ,reference_trace] at hh
  apply local_budget hc.two hc.hν (expense_nn ht β ..) (content_nn ht β ..)
    (Nat.cast_nonneg _) hu (reference_log hy ((one_le_div hc.hν).mpr hc.one) hL hd) _ hh
  change _ ≤ ev T β D - ev T β (front C D)
  rw [form_eq,map_add,ev_add,ev_add]
  linarith only [patch_diffusion h ht β hC hw hδ hc.one,patch_well h ht β hC hw hi hc.hν.le]

end AH.Split
