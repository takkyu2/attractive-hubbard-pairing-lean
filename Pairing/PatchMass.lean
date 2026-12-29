module

public import Pairing.ExtractCell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # A mesoscopic particle number bound up to a cutoff gradient term -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Effective Spectral

private theorem bound_mass {D E G V ν M W R : ℝ} {d : ℕ}
    (hd : d = 2 ∨ d = 3) (hv : 0 < ν) (hm : 1 ≤ M) (hw : 0 < W)
    (hp : 0 ≤ E) (hV : 0 ≤ V)
    (h1 : 1 ≤ 65536*(ν*M)*W^d) (h2 : 8192*(ν*M)*W^d ≤ 1)
    (hr : R ≤ 24*M)
    (hE : E ≤ 8*ν*D + 2*G + 1030*ν^2*V)
    (hD : D ≤ V/W^d + R*(2*W)^d*E) :
    ν*D ≤ 100000*ν*(ν*M)*V + G/12 := by
  have h3 : 1/W^d ≤ 65536*(ν*M) := by
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have h4 : R*(2*W)^d ≤ 1/(32*ν) := by
    rw [le_div_iff₀ (by positivity),mul_pow]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity))
      (by positivity)).trans
    rcases hd with h|h <;> rw [h] at h2 ⊢ <;> linarith only [h2]
  have h5 : V/W^d ≤ V*(65536*(ν*M)) := by
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h3 hV
  have he : R*(2*W)^d*E ≤ E/(32*ν) := by
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right h4 hp
  have hh := hD.trans (add_le_add h5 he)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hh
  linarith only [hh,hE,mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ν^2*V),show 0 ≤ ν^2*V by positivity]

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] [Fintype I]
  {δ : I → X} {ε : I → Y} {f : Y → X} {p q g : X → ℝ}
  {ν t U β M : ℝ} {w : Arc X I → ℝ} {a : X → ℝ}

structure Dilute (d : ℕ) (ν M : ℝ) : Prop where
  dim : d = 2 ∨ d = 3
  norm : 1 ≤ M
  small : 8192 * (ν*M) ≤ 1
  cap : ∀ q : ℕ, [NeZero q] → 8192 * (ν*M) * (q:ℝ)^d ≤ 1 →
    ∀ J : Type, [Fintype J] → Fintype.card J = d → resistance J (2*q) ≤ 24*M

local notation "T" => deformed δ t U w a

theorem patch_mass {L : ℕ} [NeZero L]
    (h : SmoothPatch δ ε f p q g) (hδ : Simple δ)
    (hd : Dilute (Fintype.card I) ν M) (hw : Mild ν w a) (hc : Region t U ν β)
    (hy : Grid ε L) (hL : Real.sqrt (1/ν) ≤ L)
    (hu : toll ε ν * (t/U) ≤ ν^2 * Fintype.card Y) :
    ν * ev T β (content f p) ≤ 100000*ν*(ν*M)*Fintype.card Y +
      (2*Fintype.card I * (∑ x, g x * pop T β x))/12 := by
  obtain ⟨b,hb,hbL,h1,h2⟩ := choose_width hd.dim hc.hν hL hd.norm hd.small
  have : NeZero b := ⟨by omega⟩
  have ht := deformed_symm δ t U w a hw.rev_eq
  exact bound_mass hd.dim hc.hν hd.norm (by exact_mod_cast NeZero.pos b)
    (expense_nn ht β ε f p) (Nat.cast_nonneg _) h1 h2 (hd.cap b h2 I rfl)
    (cell_budget h hδ hd.dim hw hc hy hL hu) (weighted_pin ht β hy h.inj h.unit hbL)

end AH.Split
