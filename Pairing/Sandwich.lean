module

public import Pairing.Pin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Pinning in a projected state

The operator C acts before the annihilation. In particular it can
select a sector of local pair number, without a commutation assumption
with the electronic Hamiltonian.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Block
open GibbsTrace Spectral

variable {X I : Type} [Fintype X] [Fintype I] {n : ℕ} [NeZero n]
  {A : Op X} (ha : A.IsSymm) (β : ℝ) (C : Op X)

def state (A : Op X) (β : ℝ) (C B : Op X) := ev A β (Cᵀ * B * C)

theorem state_one : state A β C 1 = ev A β (Cᵀ*C) := by rw [state,mul_one]

theorem state_sum {α : Type} (D : Finset α) (B : α → Op X) :
    state A β C (∑ i ∈ D, B i) = ∑ i ∈ D, state A β C (B i) := by
  simp only [state,Matrix.mul_sum,Matrix.sum_mul,ev_sum]

theorem state_proj (B P : Op X) :
    projected A β P (B*C) = state A β C (Bᵀ * P * B) := by
  simp only [projected,state,transpose_mul,Matrix.mul_assoc]

include ha

theorem state_square (B : Op X) : 0 ≤ state A β C (Bᵀ*B) := by
  simpa only [state,transpose_mul,Matrix.mul_assoc] using ev_square ha β (B*C)

theorem state_pos : 0 ≤ state A β C 1 := by rw [state_one]; exact ev_square ha β _

theorem state_le_one {P : Op X} (hP : Projection P) :
    state A β C P ≤ state A β C 1 := by
  have h := state_square ha β C (1-P)
  rw [hP.compl.t,hP.compl.sq,state,Matrix.mul_sub,Matrix.sub_mul,ev_sub] at h
  exact sub_nonneg.mp h

theorem pin {α : Type} [Fintype α] (F : Torus I n → X) (u : α → Torus I n)
    (hu : Function.Injective (F ∘ u)) :
    (∑ v, state A β C (pair (F (u v)) (F (u v)))) ≤
      state A β C 1 + Fintype.card α * resistance I n *
        (∑ i, ∑ z, state A β C (pairGrad (F (z + axis n i)) (F z))) := by
  let f := F ∘ u
  let G (i : I) (z : Torus I n) := b (F (z+axis n i)) - b (F z)
  let c := (Fintype.card α:ℝ)*resistance I n
  let cost (P : Op X) := (∑ v, projected A β P (b (f v)*C)) -
    c * ∑ i, ∑ z, projected A β P (G i z*C)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (resistance_nonneg ..)
  have hadd (P Q : Op X) : cost (P+Q) = cost P + cost Q := by
    simp only [cost,projected_add,sum_add_distrib,mul_add]
    ring
  have hp (x : X) (hx : x ∈ univ.image f) (P : Op X) (p : DiagProj P)
      (h : P * b x = 0) : cost P ≤ 0 := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    apply sub_nonpos.mpr
    have k := sum_le_sum (s := univ) fun w _ =>
      projected_pin ha β p.toProjection (fun i => b (F i)*C) (y := u v)
        (by change P * (b (f v) * C) = 0; rw [← Matrix.mul_assoc,h,Matrix.zero_mul]) (u w)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at k
    simp only [← Matrix.sub_mul] at k
    exact k
  obtain ⟨P,p,e,h⟩ := remove_occupied (univ.image f) hadd hp
  have h1 : (∑ v, projected A β P (b (f v)*C)) ≤ state A β C 1 := by
    simp only [state_proj,← state_sum]
    exact state_le_one ha β C (Projection.sum (fun i => p.single (f i))
      (fun i j he => empty_orthogonal (hu.ne he) (e _ (mem_image_of_mem _ (mem_univ j)))))
  have h2 : cost P ≤ state A β C 1 := sub_le_self _ (mul_nonneg hc (sum_nonneg fun i _ =>
    sum_nonneg fun z _ => projected_pos ha β p.toProjection (G i z*C))) |>.trans h1
  have he := h.trans h2
  simp only [cost,state_proj,mul_one] at he
  exact sub_le_iff_le_add.mp he

end AH.Block
