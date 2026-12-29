module

public import Pairing.ScanClass
import Mathlib.Tactic.Linarith

/-! # The small representative test and its invariant obstruction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

structure Obstruction (h : ℕ) (R : Finset (Bond n)) (u : Field n) (W : Finset (Turn n)) : Prop where
  loop : (network n).Circuit W
  excess : (h:ℤ)*(loose W R).card < flux W u

theorem bounded_or_obstruction (h : ℕ) (R : Finset (Bond n)) (u : Field n) :
    (∃ f : Height n, (∀ e ∈ R, (u+grad n f) e = 0) ∧
      ∀ e ∉ R, ((u+grad n f) e).natAbs ≤ h) ∨
    ∃ W, Obstruction h R u W := by
  rcases (network n).fit_or_cycle (rate u (limits R h)) with ⟨f,hf⟩ | ⟨W,hw,hc⟩
  · exact .inl ⟨f,limits_iff.mp ((fits_iff _ _ _).mp hf)⟩
  right
  simp only [rate,sum_sub_distrib,limits_sum,sub_neg] at hc
  exact ⟨_,hw,hc⟩

theorem residual (R : Finset (Bond n)) (u : Field n) (e : Bond n) :
    (u-restrict R u) e = if e ∈ R then 0 else u e := by
  rw [Pi.sub_apply,restrict]; split <;> simp

theorem residual_flux (W : Finset (Turn n)) (R : Finset (Bond n)) (u : Field n) :
    flux W (u-restrict R u) = flux (loose W R) u := by
  rw [flux,flux,loose,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : a.1 ∈ R <;> simp [signed,restrict,he]

def Debt (h : ℕ) (R : Finset (Bond n)) (u : Field n) (W : Finset (Turn n)) :=
  Obstruction h R (u - restrict R u) W

theorem shares.debt (hs : shares R u v) : Debt h R u W ↔ Debt h R v W := by
  suffices ∀ u v : Field n, shares R u v → Debt h R u W → Debt h R v W from
    ⟨this u v hs,this v u hs.symm⟩
  intro a b hh hd
  refine ⟨hd.loop,?_⟩
  rw [flux_sub,← hh.flux_eq hd.loop,← hh.visible,← flux_sub]
  exact hd.excess

theorem no_debt (hn : ∀ W, ¬Debt h R u W) :
    ∃ v, shares R u v ∧ ∀ e ∉ R, (v e).natAbs ≤ h := by
  rcases bounded_or_obstruction h R (u-restrict R u) with ⟨f,hf,he⟩|⟨W,hW⟩
  · refine ⟨u+grad n f,(shares.rotation u ?_).symm,?_⟩
    · intro e hr
      simpa only [Pi.add_apply,residual,ite_eq_left hr,zero_add] using hf e hr
    intro e hr
    simpa only [Pi.add_apply,residual,ite_eq_right hr] using he e hr
  exact False.elim (hn W hW)

theorem Debt.new_edge (hd : Debt h R u W) : ¬foot W ⊆ R := by
  intro hs
  have he : loose W R = ∅ := by
    exact filter_eq_empty_iff.mpr (fun a ha hn => hn (hs (mem_image.mpr ⟨_,ha,rfl⟩)))
  have ht := hd.excess
  rw [residual_flux,he] at ht
  simp [flux] at ht

end AH.Park
