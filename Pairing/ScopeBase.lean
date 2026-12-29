module

public import Pairing.ExamRare
public import Pairing.SocketFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Determinant weighting leaves every possible completion unchanged -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

variable {C : Type} (L : Frame C)
  {ρ : C → C → ℕ} {q b y ε : ℝ} {D k : ℕ}
  [Fintype σ] [DecidableEq σ]
  (A : Socket L.I L.Y σ) (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ)

namespace Frame
variable {L} {c : ℝ} {z : L.State} {o : C} {r₀ : L.Perm} {f : L.Paths}
    (P Q : L.Tests) {j₀ : L.I}

def Tests.carry (P : L.Tests) : (L.measured A M).Tests :=
  ⟨P.R,P.rank,P.test⟩

theorem carry_possible : (L.measured A M).possibleState z ↔ L.possibleState z := by
  unfold possibleState
  exact and_congr_right fun _ => ((L.measured A M).existing _ _ _).trans
    (L.existing _ _ _).symm

theorem Tests.carry_reads :
    ((P.carry A M).exam b c).reads z j₀ ↔ (P.exam b c).reads z j₀ := by
  constructor
  · rintro (h|⟨r,v,hv,ht,h⟩)
    · exact .inl h
    exact .inr ⟨r,v,(carry_possible A M).mp hv,ht,h⟩
  rintro (h|⟨r,v,hv,ht,h⟩)
  · exact .inl h
  exact .inr ⟨r,v,(carry_possible A M).mpr hv,ht,h⟩

def Tests.join (P Q : L.Tests) : L.Tests where
  R := P.R ⊕ Q.R
  rank := Sum.elim P.rank Q.rank
  test := Sum.elim P.test Q.test

theorem Tests.join_reads :
    ((P.join Q).exam b c).reads z j₀ ↔
    (P.exam b c).reads z j₀ ∨ (Q.exam b c).reads z j₀ := by
  constructor
  · rintro (h|⟨r|r,h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨r,h⟩)
    exact .inr (.inr ⟨r,h⟩)
  rintro ((h|⟨r,h⟩)|(h|⟨r,h⟩))
  · exact .inl h
  · exact .inr ⟨.inl r,h⟩
  · exact .inl h
  exact .inr ⟨.inr r,h⟩

def reserve (L : Frame C) (b c : ℝ) (r : L.Perm) (o : C) :=
  supply (fun i x => L.good b c i ∧ L.G i x) L.d (shut L.I) r o

def Tests.leftover (P : L.Tests) (b c : ℝ) (r : L.Perm) (f : L.Paths) (o : C) :=
  supply (L.picked (P.pin b c (r,shut L.I,f))) L.d (shut L.I) r o

theorem Tests.carry_leftover :
    (P.carry A M).leftover b c r₀ f o = P.leftover b c r₀ f o := by
  unfold leftover supply
  refine sum_congr rfl fun i _ => congrArg bit (propext ?_)
  constructor
  · rintro ⟨hs,⟨hi,hg⟩,he⟩
    exact ⟨hs,⟨fun hn => hi (mem_filter.mpr ⟨mem_univ _,(P.carry_reads A M).mpr
      (mem_filter.mp hn).2⟩),hg⟩,he⟩
  rintro ⟨hs,⟨hi,hg⟩,he⟩
  exact ⟨hs,⟨fun hn => hi (mem_filter.mpr ⟨mem_univ _,(P.carry_reads A M).mp
    (mem_filter.mp hn).2⟩),hg⟩,he⟩

theorem Tests.leftover_eq (h : ∀ i, L.d (r₀ i) = o → L.G i o → L.good b c i →
    ¬(P.exam b c).reads (r₀,shut L.I,f) i) :
    P.leftover b c r₀ f o = L.reserve b c r₀ o := by
  unfold leftover reserve supply
  refine sum_congr rfl fun i _ => congrArg bit (propext ?_)
  constructor
  · rintro ⟨hs,⟨hi,hg⟩,he⟩
    exact ⟨hs,⟨Classical.byContradiction fun hn => hi (mem_filter.mpr ⟨mem_univ _,.inl hn⟩),hg⟩,he⟩
  rintro ⟨hs,⟨hi,hg⟩,he⟩
  exact ⟨hs,⟨fun hn => h i he.symm (he.symm ▸ hg) hi (mem_filter.mp hn).2,hg⟩,he⟩

theorem Tests.join_leftover (h : ∀ i, L.d (r₀ i) = o → L.G i o → L.good b c i →
    ¬(P.exam b c).reads (r₀,shut L.I,f) i) :
    (P.join Q).leftover b c r₀ f o = Q.leftover b c r₀ f o := by
  unfold leftover supply
  refine sum_congr rfl fun i _ => congrArg bit (propext ?_)
  constructor
  · rintro ⟨hs,⟨hi,hg⟩,he⟩
    exact ⟨hs,⟨fun hn => hi (mem_filter.mpr ⟨mem_univ _,(P.join_reads Q).mpr
      (.inr (mem_filter.mp hn).2)⟩),hg⟩,he⟩
  rintro ⟨hs,⟨hi,hg⟩,he⟩
  have hd : L.good b c i :=
    Classical.byContradiction fun hn => hi (mem_filter.mpr ⟨mem_univ _,.inl hn⟩)
  refine ⟨hs,⟨fun hn => ?_,hg⟩,he⟩
  rcases (P.join_reads Q).mp (mem_filter.mp hn).2 with ha|ha
  · exact h i he.symm (he.symm ▸ hg) hd ha
  exact hi (mem_filter.mpr ⟨mem_univ _,ha⟩)

end Frame
end AH.Fibre.Lane
