module

public import Pairing.FibreActual
public import Pairing.ListLaw

/-! # Mixtures over arbitrary exteriors as a single family of label problems -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

structure Mix (u v : E → C) (p : Bool → C) (η : ℝ) (J : Type) where
  part : J → Deck u v p η
  weight : J → ℝ
  nn : ∀ j, 0 ≤ weight j

namespace Mix
variable [Fintype J] (M : Mix u v p η J)

abbrev Index := Σ j, (M.part j).Index

def plan : Plan u v p η M.Index where
  I x := (M.part x.1).I
  Y x := (M.part x.1).Y
  rows x := (M.part x.1).names
  ends x := (M.part x.1).ends
  weight x := M.weight x.1 * (M.part x.1).rate x.2
  nn x := mul_nonneg (M.nn x.1) ((M.part x.1).rate_nn _)
  d x := (M.part x.1).d
  K x := (M.part x.1).kernel x.2
  G x := (M.part x.1).offer x.2
  P x := quote u v p (M.part x.1).d ((M.part x.1).kernel x.2)
    ((M.part x.1).offer x.2) (M.part x.1).α
  terms x := ((M.part x.1).grants x.2).contract

abbrev Field := ∀ j, (M.part j).Perm → ((M.part j).I → (M.part j).X) → ℝ

def realSum (F : M.Field) :=
  ∑ j, M.weight j * ∑ r, (M.part j).actual r (shut _) (F j r)

def cutSum (z : Bool) :=
  ∑ j, M.weight j * ∑ i, ∑ r, (M.part j).actual r (cut i z) (fun _ => 1)

def value (F : M.Field) (x : M.plan.In) :=
  F x.1.1 x.2 (Roll.take (line x.2 (shut _)) x.1.2.1)

end Mix
end AH.Fibre
