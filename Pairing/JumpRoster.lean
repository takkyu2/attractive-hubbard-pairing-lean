module

public import Pairing.Tickets
public import Pairing.ScanEstimate
import Mathlib.Tactic.Positivity

/-! # Read every moving tile once and charge no time index for a quiet tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

variable {T' : Record X (side n)}

variable {ρ : Type} [Fintype ρ] {q : ρ → Leap B J} {w : Tickets D q}
local notation "Π₁" => likelihood e S D T q t β h

variable [Fintype B] {E : Finset (Deck e I F c S D T L)} {f : ρ → Deck e I F c S D T L}
open Wick.Clock.ArrayCore
local notation "Λ₀" => pieces Λ 𝒜

structure JumpRoster (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (E : Finset (Deck e I F c S D T L))
    (q : ρ → Leap B J) (w : Tickets D q) (f : ρ → Deck e I F c S D T L) : Prop where
  inj : Function.Injective f
  sub : ∀ a, f a ∈ E
  fires : ∀ a, Fired e F c S D T (q a) (w a) (display e I F c S D T L (f a))
  cover : ∀ v ∈ E, ∀ s d, display e I F c S D T L v = .move s d → v ∈ Set.range f

variable (p : JumpRoster e I F c S D T L E q w f) (g : Scan e δ F c S D T K L h)
include p g

omit [Fintype ρ] in
theorem JumpRoster.distinct : Function.Injective (fun a => (q a).bin) := by
  intro a b hq
  obtain ⟨s,d,he,ha,hb⟩ := (p.fires a).tags
  obtain ⟨s',d',he',ha',hb'⟩ := (p.fires b).tags
  rw [show (q a).bin = (q b).bin from hq] at ha hb
  exact p.inj (Subtype.ext (he.trans ((g.alone ha hb ha' hb').trans he'.symm)))

theorem JumpRoster.count : Fintype.card ρ ≤ K := by
  let W := moving F c D Φ
  have hu (a : ρ) : (q a).bin ∈ W := by
    obtain ⟨s,d,he,ha,hb⟩ := (p.fires a).tags
    exact mem_filter.mpr ⟨mem_univ _,ha.changes⟩
  have h₀ := Fintype.card_le_of_injective
    (fun a => (⟨(q a).bin,hu a⟩ : ↥W))
    (fun a b h => p.distinct g (congrArg Subtype.val h))
  rw [Fintype.card_coe] at h₀
  exact h₀.trans g.read.count

theorem JumpRoster.exact_price :
    (∏ j ∈ E, (Λ₀ j).volume^2) =
      (∏ a, liveMass T (D (q a).bin) Φ (q a).arrival (q a).departure t β h) * Π₁ w := by
  have hs : univ.image f ⊆ E := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact p.sub a
  have hh (j) (hj : j ∈ E) (hn : j ∉ univ.image f) : (Λ₀ j).volume ^ 2 = 1 := by
    change ((𝒜 j).tile Λ).volume ^ 2 = 1
    cases he : 𝒜 j with
    | quiet => exact one_pow _
    | move s d =>
      obtain ⟨a,rfl⟩ := p.cover j hj s d he
      exact (hn (mem_image.mpr ⟨a,mem_univ _,rfl⟩)).elim
  rw [← prod_subset hs hh,prod_image p.inj.injOn,likelihood,← prod_mul_distrib]
  exact prod_congr rfl fun a _ => (p.fires a).volume g

end AH.Census.Group
