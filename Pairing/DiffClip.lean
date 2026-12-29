module

public import Pairing.DiffSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extending a height with a locally constant constraint -/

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

theorem Passage.flat (hw : Passage W x y)
    (hf : ∀ e ∈ foot W, grad n g e = 0) : g x = g y := by
  apply (hw.move (fun z => g x = g z) _ rfl).1
  intro t ht hx
  have ha := hf t.1 (mem_image.mpr ⟨_,ht,rfl⟩)
  have hs := signed_grad g t
  rw [signed,ha] at hs
  exact hx.trans (sub_eq_zero.mp (hs.symm.trans (by simp)))

theorem Passage.control (hw : Passage W x y)
    (hf : ∀ e ∈ incident (cloud 2 (ends L)), grad n g e = 0)
    (hg : (g x - g y).natAbs ≤ K*dist x y) :
    g x - g y ≤ ((4*K:ℕ):ℤ)*(loose W L).card := by
  by_cases hd : rich 2 (ends L) (points W)
  · rw [hw.flat (fun e he => hf e (incident_iff.mpr (.inl (hd.into (ends_tail he))))),sub_self]
    exact mul_nonneg (by omega) (by omega)
  have ha : 4*(loose W L).card ≥ dist x y := by
    have he := hw.chain.diameter hw.ends_in.1 hw.ends_in.2
    have hb := spare W L
    have hc := loose_size W L
    have hi : ¬ (points W).card ≤ 2*(points W ∩ ends L).card := fun ht => hd ⟨hw.chain,ht⟩
    omega
  have hs : (g x - g y).natAbs ≤ 4*K*(loose W L).card :=
    hg.trans ((Nat.mul_le_mul_left K ha).trans_eq (by ring))
  rw [← Int.natCast_mul]
  omega

theorem clip_height (g : Height n) (U : Finset (Site n)) (L : Finset (Bond n))
    (hf : ∀ e ∈ incident (cloud 2 (ends L)), grad n g e = 0)
    (hg : ∀ x ∉ U, ∀ y ∉ U, (g x - g y).natAbs ≤ K*dist x y) :
    ∃ f : Height n, (∀ x ∉ U, f x = g x) ∧ (∀ e ∈ L, grad n f e = 0) ∧
      ∀ e, (grad n f e).natAbs ≤ 4*K := by
  let d (t : Turn n) := limits L (4*K) t.1
  have hd (a) : 0 ≤ d a := by unfold d limits; split <;> omega
  rcases (network n).fit_or_pins d (fun x => x ∉ U) g hd with ⟨f,hf',he⟩|⟨p,x,y,t,W,W',hx,hy,h₁,h₂,he⟩
  · have ha : (network n).fits (rate 0 (limits L (4*K))) f := by
      simpa only [Potential.Graph.fits,rate,signed,Pi.zero_apply,neg_zero,ite_self,sub_zero] using he
    have hb := (fits_iff _ _ _).mp ha
    simp only [Pi.zero_apply,zero_add] at hb
    obtain ⟨hh,hi⟩ := limits_iff.mp hb
    refine ⟨f,hf',hh,fun e => ?_⟩
    by_cases ht : e ∈ L
    · rw [hh e ht]; simp
    exact hi _ ht
  exact False.elim (he.not_ge (((passage (t := t) h₁ h₂).control hf (hg _ hx _ hy)).trans
    (loose_span W W' t L (4*K))))

end AH.Park
