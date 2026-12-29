module

public import Pairing.ThinTails
public import Pairing.FixedWitness
public import Pairing.VeilSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mark estimates are simultaneous under the actual law before testing -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)
local notation "L₀" => law I hp

variable {Λ : Type} {ν : Mean Λ} {α : Λ → I → Bool} {π : I → C}
    {U : Ω → C → Finset I} {A : Ω → Finset I} {Y : Ω → Finset C}
local notation "μ₁" => Fibre.Lane.Edition.mixLaw ν μ

def independent (ν : Mean Λ) (hp : Allowed p) (α : Λ → I → Bool) :=
  ∀ F, ν (fun x => F (α x)) = law I hp F

def Localized (d : C → C → ℕ) (r : ℕ) (π : I → C) (U : Ω → C → Finset I) :=
  ∀ o c i, i ∈ U o c → d (π i) c ≤ r

local notation "Q₁" => Localized d r π U
local notation "θ" => independent ν hp α

omit [Fintype I] in
theorem Localized.disjoint (h : Q₁) (hd : Measure d)
    {S : Finset C} (hs : farSet d r S) (o : Ω) :
    Set.PairwiseDisjoint (S : Set C) (U o) := by
  intro c hc c' hc' hne
  refine disjoint_left.mpr fun i hi hi' => ?_
  have hx := h o c i hi
  have hy := h o c' i hi'
  have hz := hd.tri c (π i) c'
  rw [hd.symm c (π i)] at hz
  have hf := hs c hc c' hc' hne
  omega

theorem independent.uniform (ht : θ)
    {P : Ω → C → (I → Bool) → Prop}
    (hj : ∀ o (S : Finset C), farSet d r S →
      L₀ (fun x => bit (∀ c ∈ S, P o c x)) ≤ a^S.card) :
    UniformTest μ₁ d r (fun z c => P z.1 c (α z.2)) a := by
  intro S hs
  refine le_trans ?_ (μ.const (a^S.card)).le
  refine μ.mono fun o => ?_
  exact (ht (fun x => bit (∀ c ∈ S, P o c x))).trans_le (hj o S hs)

theorem independent.low (ht : θ) (h : Q₁) (hd : Measure d) (a H : ℝ) :
    UniformTest μ₁ d r (fun z c => shortage p a H (U z.1 c) (α z.2)) (Real.exp (-a)) :=
  ht.uniform (P := fun o c => shortage p a H (U o c)) hp fun o _ hs =>
    few hp (h.disjoint hd hs o) a H

theorem independent.high (ht : θ) (h : Q₁) (hd : Measure d) (a : ℝ) (N : ℕ) :
    UniformTest μ₁ d r (fun z c => overflow p a N (U z.1 c) (α z.2)) (Real.exp (-a)) :=
  ht.uniform (P := fun o c => overflow p a N (U o c)) hp fun o _ hs =>
    many hp (h.disjoint hd hs o) a N

end AH.Thinning
