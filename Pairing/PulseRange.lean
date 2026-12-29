module

public import Pairing.PulseDress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided coverage and an outer bound on rows independent of all pin values -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓐" => array T G V a f

variable {a' f' : κ' → Strip X I (side n)}
local notation "c₁" => position M 𝓐

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

def covered (G : Finset (Strip X I (side n))) : Set (Node X I (side n)) :=
  {w | ∃ s ∈ G, ∃ i, s.pos i = w}

def through (G : Finset (Strip X I (side n))) (w : Node X I (side n)) :=
  w ∈ covered G ∧ ∃ y ∈ covered G, y.2 = w.2 ∧ w.1.val + 1 = y.1.val

def edge (G : Finset (Strip X I (side n))) (w : Node X I (side n)) :=
  ∃ s ∈ G, s.site = w.2 ∧ s.lo ≤ w.1 ∧ w.1 ≤ s.hi

namespace Assembly

variable (g : Assembly T G V a f)
include g

theorem cols : Set.range c₁ = covered G := by
  ext w
  simp only [carried_iff,covered,Set.mem_ofPred_eq,g.legs]

theorem inside (hw : through G w) : w ∈ Set.range (origin M 𝓐) ∧ w ∈ Set.range c₁ := by
  obtain ⟨z,x⟩ := w
  obtain ⟨h₀,⟨z',x'⟩,h₁,hx,hz⟩ := hw
  change x' = x at hx
  subst x'
  rw [g.cols (M := M)]
  refine ⟨?_,h₀⟩
  by_contra hn
  have ht : Tiled ℛ M 𝓐 := g.tiled
  have he {u} (hu : u ∈ covered G) : backbone ℛ (z,x) u = 0 := by
    rw [← g.cols (M := M)] at hu
    obtain ⟨i,rfl⟩ := hu
    exact ht.right (fun k hk => hn ⟨k,hk⟩) i
  by_cases hu : atPin ℛ z x true
  · have hh := he h₀
    rw [backbone_full _ hu,spike,ite_eq_left rfl] at hh
    exact one_ne_zero hh
  change z.val+1 = z'.val at hz
  have hlt : z < z' := by omega
  have hh := he h₁
  simp only [backbone,Matrix.of_apply,hu,ite_false,free_between (z',x) hz,
    spike,Prod.mk.injEq,hlt.ne,false_and,ite_true,zero_sub,sub_zero,ite_self] at hh
  norm_num at hh

theorem outside (hw : w ∈ Set.range (origin M 𝓐)) : edge G w := by
  obtain ⟨i,rfl⟩ := hw
  have ht : Tiled ℛ M 𝓐 := g.tiled
  obtain ⟨j,hj⟩ := Placed.witness M (ht.valid i.1) i.2
  let v : Labels M 𝓐 := ⟨i.1,j⟩
  change backbone ℛ (origin M 𝓐 i) (c₁ v) ≠ 0 at hj
  have hc : c₁ v ∈ covered G := (g.cols (M := M)).subset (Set.mem_range_self v)
  obtain ⟨s,hs,k,hk⟩ := hc
  rw [← hk] at hj
  have hh := s.loc k
  obtain ⟨hx,he⟩ := previous (by change s.time k ≠ 0; exact (lt_of_le_of_lt (Fin.zero_le _) hh.1).ne') hj
  refine ⟨s,hs,hx.symm,?_⟩
  change (origin M 𝓐 i).1 = s.time k ∨ (origin M 𝓐 i).1.val+1 = (s.time k).val at he
  omega

end Assembly

end Pulse
end AH.Census.Group
