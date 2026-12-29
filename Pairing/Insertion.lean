module

public import Pairing.SeedGain
public import Pairing.ExtractCell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Entropy and energy balance after local replacement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open GibbsTrace Effective Tensor Copy Split Block Walk Spectral

private theorem budget {E N G F Z u V B ν c : ℝ} (hb : 10^24 ≤ ν*B) (hv : 0 < ν)
    (he : 0 ≤ E) (hn : 0 ≤ N) (hw : 0 ≤ V)
    (hu : u ≤ ν^2*V/10^20) (hz : Z ≤ 1027*V/(1/ν))
    (hf : E-G + -3*ν*N + c/2 ≤ F)
    (hc : B*F ≤ Z + (1/ν*E + N) + B*u) :
    c/2 ≤ 4*ν*N + G + ν^2*V/10^18 := by
  have hbp : 0 < B := pos_of_mul_pos_right (by linarith only [hb] : 0 < ν*B) hv.le
  have h₁ : 1/ν*E ≤ B*E := by
    apply mul_le_mul_of_nonneg_right _ he
    rw [div_le_iff₀ hv]; linarith only [hb]
  have h₂ : N ≤ B*ν*N := by linarith only [mul_le_mul_of_nonneg_right hb hn,hn]
  rw [one_div,div_inv_eq_mul] at hz
  have h₃ : Z ≤ B*(ν^2*V/10^20) := by
    linarith only [hz,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ν*V),
      show 0 ≤ ν*V by positivity]
  apply le_of_mul_le_mul_left _ hbp
  linarith only [h₁,h₂,h₃,hc,mul_le_mul_of_nonneg_left hu hbp.le,
    mul_le_mul_of_nonneg_left hf hbp.le,show 0 ≤ B*(ν^2*V) by positivity]

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {δ : I → X} {ε : I → Y} {η : I → Z} {f : Z → X} {j : Y → X} {p q g : X → ℝ}
  {A : Op X} {ν t U β c : ℝ} {w : Arc X I → ℝ} {a : X → ℝ} {C : Iso X Z}
local notation "T" => deformed δ t U w a
local notation "D" => effective δ w a

theorem insert_bound {L : ℕ} [NeZero L]
    (h : SmoothPatch δ η f p q g) (hδ : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Mild ν w a) (hc : Region t U ν β)
    (hy : Grid η L) (hL : Real.sqrt (1/ν) ≤ L)
    (hu : toll η ν * (t/U) ≤ ν^2 * Fintype.card Z/10^20)
    (hb : 10^24 ≤ ν*(β*scale t U)) (hr : (Fintype.card Y:ℝ)*(1000*(t/U))^2 ≤ 1/2)
    (d : Divider f p q C) (hi : Cleared j C) (h₀ : ∀ y, j y ∈ univ.image f)
    (hs : Simple ε) {v : Ket Y} (hv : Paired v) (hm : mass v = 1)
    (r : Rim δ ε j v) (h₁ : 0 ≤ c)
    (hh : 2*bracket v (pairK ε) - ν/2 * bracket v (double Y) ≤ -c) :
    c/2 ≤ 4*ν*ev T β (content f p) +
      2*Fintype.card I * (∑ x, g x * pop T β x) + ν^2*Fintype.card Z/10^18 := by
  have hd' : Fintype.card I ≤ 3 := by omega
  have ht := deformed_symm δ t U w a hw.rev_eq
  obtain ⟨m⟩ := exists_move r.inj
  obtain ⟨W,hW⟩ := prepare hv hm
  have hh' := gain m hW hi r ht β hw hs hc.one h₁ hh
    (available m r.inj d.toPassive hi (rare_deformed δ hc hd hw.toAdmissible) hr)
  have hz := reference_symm η (1/ν)
  have hc' := preserve m r.inj hW d.toPassive h₀
  have he := variation δ hd hw.toAdmissible hc hδ hc' hz (resolve _ hz)
  have eq : (inject m W C)ᵀ * right (Fock X) (Fock Z) (reference η (1/ν) 1 (1/ν)) *
      inject m W C = (1/ν) • expense η f p + content f p :=
    (fee_fixed m r.inj hW C _).trans (back_reference d ..)
  rw [eq,ev_add,ev_smul,card_image_of_injective _ h.inj,card_univ,reference_trace] at he
  apply budget hb hc.hν (expense_nn ht β ..) (content_nn ht β ..)
    (Nat.cast_nonneg _) hu (reference_log hy ((one_le_div hc.hν).mpr hc.one) hL hd) _ he
  change _ ≤ ev T β D - ev T β (front (inject m W C) D)
  refine le_trans (b := ev T β D - ev T β (front C D) + c/2) (add_le_add_left ?_ _) ?_
  · rw [form_eq,map_add,ev_add,ev_add]
    linarith only [patch_diffusion h ht β d hw hδ hc.one,patch_well h ht β d hw hd' hc.hν.le]
  linarith only [hh']

end AH.Seed
