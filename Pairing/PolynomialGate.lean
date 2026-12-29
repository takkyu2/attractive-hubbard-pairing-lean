module

public import Pairing.Graded
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # Removing exceptional roots along a line of one-colour gates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace


def Algebraic (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, ∀ t, p.eval t = f t

namespace Algebraic

variable {f g h : ℝ → ℝ} {ι : Type}

theorem const (a : ℝ) : Algebraic (fun _ => a) := ⟨Polynomial.C a,by simp⟩

theorem arg : Algebraic (fun t => t) := ⟨Polynomial.X,by simp⟩

theorem mul (hf : Algebraic f) (hg : Algebraic g) : Algebraic (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp [hp,hq]⟩

theorem add (hf : Algebraic f) (hg : Algebraic g) : Algebraic (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,by simp [hp,hq]⟩

theorem sub (hf : Algebraic f) (hg : Algebraic g) : Algebraic (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,by simp [hp,hq]⟩

theorem sq (hf : Algebraic f) : Algebraic (fun t => f t ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem extend (hf : Algebraic f) (hg : Algebraic g) (hh : Algebraic h)
    (h₁ : f 1 ≠ 0) (he : ∀ t, f t ≠ 0 → g t = h t) : g 0 = h 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg.sub hh
  change ∀ t, q.eval t = g t - h t at hq
  have h₀ : p * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_zero,hp,hq]
    by_cases e : f t = 0
    · rw [e,zero_mul]
    rw [he t e,sub_self,mul_zero]
  rcases mul_eq_zero.mp h₀ with rfl|rfl
  · exact (h₁ (by rw [← hp,Polynomial.eval_zero])).elim
  exact sub_eq_zero.mp (by rw [← hq,Polynomial.eval_zero])

theorem sum (S : Finset ι) {p : ℝ → ι → ℝ} (hp : ∀ i, Algebraic (fun t => p t i)) :
    Algebraic (fun t => ∑ i ∈ S, p t i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert a S ha ih => simp only [sum_insert ha]; exact (hp a).add ih

theorem prod (S : Finset ι) {p : ℝ → ι → ℝ} (hp : ∀ i, Algebraic (fun t => p t i)) :
    Algebraic (fun t => ∏ i ∈ S, p t i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert a S ha ih => simp only [prod_insert ha]; exact (hp a).mul ih

variable {κ μ : Type}

def Entries (M : ℝ → Matrix ι κ ℝ) := ∀ i j, Algebraic (fun t => M t i j)

theorem fixed (M : Matrix ι κ ℝ) : Entries (fun _ => M) := fun _ _ => const _

theorem Entries.mul [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ}
    (ha : Entries A) (hb : Entries B) : Entries (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum _ fun k => (ha i k).mul (hb k j)

variable [Fintype ι] {M : ℝ → SqR ι}

theorem Entries.trace (hm : Entries M) : Algebraic (fun t => (M t).trace) :=
  sum _ fun i => hm i i

theorem Entries.det [DecidableEq ι] (hm : Entries M) :
    Algebraic (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ => (const _).mul (prod _ fun i => hm (σ i) i)

theorem sequence [DecidableEq ι] {n : ℕ} {P : ℝ → Fin n → SqR ι}
    (hp : ∀ i, Entries (fun t => P t i)) : Entries (fun t => ordered (P t)) := by
  induction n with
  | zero => simp only [ordered,List.ofFn_zero,List.prod_nil]; exact fixed _
  | succ n ih =>
    simp only [ordered,List.ofFn_succ,List.prod_cons]
    exact (hp 0).mul (ih (P := fun t i => P t i.succ) (fun _ => hp _))

end Algebraic
end AH.Wick.Clock
