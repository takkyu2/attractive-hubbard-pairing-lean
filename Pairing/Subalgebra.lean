module

public import Pairing.CutMap

/-! # The second leg identifies a full local matrix algebra -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Copy.Move
open Tensor

variable {X Y : Type} [Fintype X] [Fintype Y] {f : Y → X} (m : Move f)
local notation "U" => m.isometry
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R" => Tensor.right (Fock X) (Fock Y)

omit [Fintype Y] in
theorem vacant {i : Fock Y} (h : ∀ y, emptySite y i) : i = vac Y :=
  Prod.ext (funext fun y => (h y).1) (funext fun y => (h y).2)

theorem vacuum {A : Iso X Y} (h : ∀ y s, R (num s y) * A = 0) :
    embed X Y * ((embed X Y)ᵀ * A) = A := by
  have he (a : Fock X) (b : Fock Y) (j : Fock X) (hb : b ≠ vac Y) : A (a,b) j = 0 := by
    by_contra hn
    apply hb
    apply vacant
    intro y
    have hv (s : Bool) : (if s then b.2 else b.1) y = false := by
      by_contra! hk
      have hh : (if s then b.2 else b.1) y = true := by simpa using hk
      have he := congrArg (fun B : Iso X Y => B (a,b) j) (h y s)
      change (((1 : Op X) ⊗ₖ num s y)*A) (a,b) j = (0:Iso X Y) (a,b) j at he
      simp [num_diag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,diagonal_apply,hh] at he
      exact hn he
    exact ⟨hv false,hv true⟩
  ext ⟨a,b⟩ j
  by_cases hb : b = vac Y
  · simp [Matrix.mul_apply,embed,hb]
  simp [Matrix.mul_apply,embed,hb,he a b j hb]

theorem lift (hf : Function.Injective f) (B : Op Y) :
    R B * U = U * m.inner B := by
  have he (y : Y) (s : Bool) :
      R (num s y) * m.T = m.T * L (num s (f y)) := by
    have e := m.exchange (.inl (f y,s))
    rw [inside hf] at e
    change m.T * L (c s (f y)) * m.Tᵀ = aux X (y,s) at e
    rw [← aux_num,← m.compose (m.transpose e) e,left_t,num,map_mul,
      Matrix.mul_assoc _ m.Tᵀ,m.unit,Matrix.mul_one]
  have hv (y : Y) (s : Bool) :
      R (num s y)*(m.T*(R B*U)) = 0 := by
    rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,← Matrix.mul_assoc (L _),
      (Tensor.commute ..).eq,Matrix.mul_assoc _ (L _),num,map_mul,Matrix.mul_assoc _ (L (c _ _)),
      m.removed hf,Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero]
  have hx := congrArg (m.Tᵀ * ·) (vacuum hv).symm
  rw [← Matrix.mul_assoc,m.unit,Matrix.one_mul,← Matrix.mul_assoc m.Tᵀ] at hx
  change _ = U * (Uᵀ * R B * U)
  rw [Matrix.mul_assoc Uᵀ,isometry,transpose_mul,transpose_transpose,Matrix.mul_assoc (embed X Y)ᵀ]
  exact hx

theorem inner_one : m.inner 1 = 1 := by
  change Uᵀ * R 1 * U = _
  rw [map_one,Matrix.mul_one,m.iso]

theorem inner_t (B : Op Y) : (m.inner B)ᵀ = m.inner Bᵀ := by
  change (Uᵀ * R B * U)ᵀ = Uᵀ * R Bᵀ * U
  rw [transpose_mul,transpose_mul,right_t,transpose_transpose,Matrix.mul_assoc]

theorem inner_mul (hf : Function.Injective f) (B D : Op Y) :
    m.inner (B*D) = m.inner B * m.inner D := by
  apply m.pullback
  rw [map_mul,Matrix.mul_assoc,m.lift hf,← Matrix.mul_assoc,m.lift hf,Matrix.mul_assoc]

theorem inner_b (y : Y) : m.inner (b y) = b (f y) :=
  m.pullback (m.intertwine (m.inner_pair y))

theorem exterior {x : X} (hx : x ∉ Set.range f) (s : Bool) (D : Op Y) :
    Commute (c s x) (m.inner D) ∧ Commute (c s x)ᵀ (m.inner D) := by
  have h (A : Op X) (ha : m.T * L A * m.Tᵀ = L A)
      (ha' : m.T * L Aᵀ * m.Tᵀ = L Aᵀ) : Commute A (m.inner D) := by
    have e := congrArg Matrix.transpose (m.intertwine ha')
    rw [transpose_mul,transpose_mul,left_t,transpose_transpose] at e
    change A * (Uᵀ * R D * U) = (Uᵀ * R D * U) * A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← e,Matrix.mul_assoc Uᵀ,
      (Tensor.commute ..).eq,← Matrix.mul_assoc,Matrix.mul_assoc,
      m.intertwine ha]
    simp only [Matrix.mul_assoc]
  have hb := m.fixed hx s
  have he := m.transpose hb
  rw [left_t] at he
  exact ⟨h _ hb he,h _ he (by rw [transpose_transpose]; exact hb)⟩

end AH.Copy.Move
