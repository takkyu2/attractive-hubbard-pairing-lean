module

public import Pairing.EditionCoverage
public import Pairing.QuotaAtoms

/-! # Indexing the closed and open readings by one physical key -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
local notation "𝒯" => Record X (side n)
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}

structure Scene.Classifies (s : Scene C X I n)
    (read : Option Bool → Record X (side n) → Λ) (k : Λ) : Prop where
  closed : ∀ r f, s.accepted r (shut _) f → read none (s.full r (shut _) f) = k
  opened : ∀ z i r f, s.accepted r (cut i z) f → read (some z) (s.full r (cut i z) f) = k
  covers : ∀ T, read none T = k → ∃ r f, s.accepted r (shut _) f ∧ s.full r (shut _) f = T

variable [Fintype Ω]
namespace Edition

def keys (P : Ω → 𝒯 → Prop) (key : Ω → Option Bool → 𝒯 → Λ) : Finset (Ω × Λ) :=
  (univ.filter (fun p : Ω × 𝒯 => P p.1 p.2)).image
    (fun p => (p.1,key p.1 none p.2))

local notation "𝑲" => (Edition.keys P key)

local notation "𝑱" => (↥𝑲)

omit [Fintype I] [AddCommGroup X] in
theorem mem_keys : (x,k) ∈ 𝑲 ↔ ∃ T, P x T ∧ key x none T = k := by
  constructor
  · rintro h
    obtain ⟨⟨x',T⟩,hx,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨_,(mem_filter.mp hx).2,rfl⟩
  rintro ⟨T,hT,rfl⟩
  exact mem_image.mpr ⟨(x,T),mem_filter.mpr ⟨mem_univ _,hT⟩,rfl⟩

structure Sorted (D₀ : Edition C 𝑱 Ω δ n t U μ β i₀) : Prop where
  coin : ∀ j, D₀.coin j = j.val.1
  reads : ∀ j, (D₀.scene j).Classifies (key j.val.1) j.val.2

end Edition

end AH.Fibre.Lane
