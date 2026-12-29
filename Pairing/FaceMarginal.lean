module

public import Pairing.FaceLedger

/-! # Observations and local states at a measured face -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Wire

open Filter Topology
open scoped Kronecker Matrix.Norms.Operator

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  {n m : ℕ} (a : Coord n)

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq ι] in
theorem marginal (P : ι → Prop) (S : α → SqR ι) (g : Coord n → α → σ) (f : (Coord n → σ) → ℝ) :
    (∑ T : Coord n → α, f (fun k => g k (T k)) * clip a P (S ∘ T)) =
    ∑ R : Coord n → σ, f R * (clip a P
      (fun k => ∑ q, if g k q = R k then S q else 0)) := by
  simp_rw [clip,Matrix.sum_apply,Matrix.ite_apply,Matrix.zero_apply,Fintype.prod_sum]
  simp only [Finset.mul_sum,Function.comp_apply]
  rw [sum_comm,sum_comm (s := (univ : Finset (Coord n → σ)))]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : P (u a)
  · simp only [hu,ite_true,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_eq_single (fun k => g k (T k))]
    · simp
    · intro R _ h
      obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      have he : g k (T k) ≠ R k := Ne.symm hk
      rw [prod_eq_zero (mem_univ k) (by rw [ite_eq_right he]),mul_zero]
    simp
  simp [hu]


variable {X J : Type} [Fintype X] [Fintype J] (e : J ↪ X)
    (S : Finset (Coord n)) (Q : Fock J → Prop)

theorem resolve (ha : live S a) (T : Coord n → Op X) :
    clip a (fun i => Q (restrict e i)) T =
      ∑ z : State J n, if Q (z a) then (cycleProd
        (fun k => screen e S (k-1) (z (k-1)) * T k * screen e S k (z k))).trace else 0 := by
  have pass (p : Prop) (f : State X n → ℝ) : (if p then ∑ s, f s else 0) =
      ∑ s, if p then f s else 0 := by by_cases hp : p <;> simp [hp]
  simp only [clip,cycle_trace,pass]
  rw [sum_comm (s := univ) (t := univ) (f := fun z : State J n => _)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun i => classify e S i (b i))]
  · have hc : classify e S a (b a) = restrict e (b a) := ite_eq_left ha
    simp [hc,screen,diagonal_mul,mul_diagonal]
  · intro z _ h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    change z k ≠ classify e S k (b k) at hk
    split
    · apply prod_eq_zero (mem_univ k)
      rw [screen,screen,Matrix.mul_diagonal,ite_eq_right (Ne.symm hk),mul_zero]
    rfl
  simp

end AH.Census.Face
