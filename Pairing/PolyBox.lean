module

public import Pairing.PolyCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A local weighted norm and the cost of deleting a prescribed set -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

def box (T : Finset X) (f : Finset X → ℝ) (M : ℝ) :=
  ∀ R ⊆ T, |f R| * 2^R.card ≤ M

theorem box.pos (h : box T f M) : 0 ≤ M := (mul_nonneg (abs_nonneg _) (by positivity)).trans (h T Subset.rfl)

theorem box.peak (T : Finset X) (f : Finset X → ℝ) :
    ∃ R ⊆ T, box T f (|f R| * 2^R.card) := by
  obtain ⟨R,hr,hm⟩ := T.powerset.exists_max_image (fun S => |f S| * 2^S.card)
    ⟨∅,mem_powerset.mpr (empty_subset T)⟩
  exact ⟨R,mem_powerset.mp hr,fun S hS => hm S (mem_powerset.mpr hS)⟩

theorem box.mono (h : box T f M) {N : ℝ} (hn : M ≤ N) : box T f N :=
  fun R hR => (h R hR).trans hn

theorem box.plus (h : box T f M) {N : ℝ} (hg : box T g N) :
    box T (f+g) (M+N) := by
  intro R hR
  rw [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity : (0:ℝ) ≤ 2^R.card)).trans
    (by rw [add_mul]; exact add_le_add (h R hR) (hg R hR))

theorem box.recover {N : ℝ} (hg : box T g M) (h : box T (f-g) N) :
    box T f (N+M) := by simpa only [sub_add_cancel] using h.plus hg

theorem System.cut (P : System I X) (i : I) (h : box T f M) :
    box T (P.step i f) (P.amount i * 2^(P.used i).card * M) := by
  intro R hR
  rw [System.step]
  have hu := P.nn i
  split
  · rename_i hr
    have hd := (P.inside i).trans hr
    have hc := card_sdiff_add_card_eq_card hd
    have he : (2:ℝ)^R.card = 2^(R \ P.used i).card * 2^(P.used i).card := by
      rw [← pow_add,hc]
    rw [he,abs_mul,abs_of_nonneg hu]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h (R \ P.used i) (sdiff_subset.trans hR)) (by positivity))
    exact le_of_eq (by ring)
  rw [abs_zero,zero_mul]
  have := h.pos
  positivity

end AH.Cluster
