module

public import Pairing.GasBlock
public import Pairing.PinEdit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifying each static piece from one physical clock column -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "K₁" => Tiled ℛ M A
local notation "𝓒" => Set.range (position M A)
local notation "𝓥" => Fin (side n)
def short (T : Record X (side n)) (A : σ → Block X I n) (L : ℕ) :=
  ∀ i, (foot I T (A i)).card ≤ 4*L

local notation "h₄" => short T A L

def gate (I : Type) [Fintype I] (x : X) (u : Fin (side n)) : Node X I (side n) :=
  (gateSlot u (.inr x),x)

def shows (T : Record X (side n)) (z : Block X I n) (x : X) (p : Bool) (u : 𝓥) :=
  ∃ a, z = .quiet a p ∧ a.site = x ∧ u ∈ track T a

def seen (T : Record X (side n)) (A : σ → Block X I n) (x : X) (p : Bool)
    (u : 𝓥) (a : Strip X I (side n)) :=
  .quiet a p ∈ Set.range A ∧ a.site = x ∧ u ∈ track T a

theorem target (hs : s.BoundedBy ℛ p p) (hx : s.site = x) (hu : u ∈ track T s) :
    ∃ i : ((Placed.quiet s p).tile M).Port,
      (Placed.quiet s p).target M i = gate I x u := by
  obtain ⟨_,hl,hr⟩ := (Panel.active hs (.inr x)).mp hu
  obtain ⟨i,hi⟩ := (s.pos_iff _).mpr ⟨hl,hr.le⟩
  exact ⟨i,Prod.ext hi hx⟩

theorem shown (hz : z.valid ℛ) (h : shows T z x p u) :
    ∃ i : (z.tile M).Port, z.target M i = gate I x u := by
  obtain ⟨a,rfl,hx,hu⟩ := h
  exact target hz hx hu

theorem single (h : K₁) {i j : σ} (hi : shows T (A i) x p u)
    (hj : shows T (A j) x q u) : i = j := by
  obtain ⟨a,ha⟩ := shown (M := M) (h.valid i) hi
  obtain ⟨b,hb⟩ := shown (M := M) (h.valid j) hj
  exact of_not_not fun hn => h.disjoint _ _ hn _ _ (ha.trans hb.symm)

theorem seen.pinned (hs : seen T A x p u s) (h : K₁) : s.BoundedBy ℛ p p := by
  obtain ⟨⟨i,he⟩,_⟩ := hs
  have hh := h.valid i
  rw [he] at hh
  exact hh

theorem seen.column (hs : seen T A x p u s) (h : K₁) : gate I x u ∈ 𝓒 := by
  obtain ⟨⟨i,he⟩,hx,hu⟩ := hs
  obtain ⟨a,ha⟩ := shown (M := M) (h.valid i) ⟨s,he,hx,hu⟩
  exact ⟨⟨i,a⟩,ha⟩

theorem from_column (h : K₁) (hc : gate I x u ∈ 𝓒)
    (hs : s.BoundedBy ℛ p p) (hx : s.site = x) (hu : u ∈ track T s) : seen T A x p u s := by
  obtain ⟨⟨i,a⟩,ha⟩ := hc
  obtain ⟨b,hb⟩ := target (M := M) hs hx hu
  have hh : (Placed.quiet s p).valid ℛ := hs
  rcases Placed.collision (L := M) (h.valid i) hh (i := a) (j := b) (ha.trans hb.symm) with
    he|⟨_,_,_,_,_,he,_⟩
  · exact ⟨⟨i,he⟩,hx,hu⟩
  contradiction

omit [AddCommGroup X] in
theorem seen.bound (hs : seen T A x p u s) (hl : h₄) : (track T s).card ≤ 4*L := by
  obtain ⟨⟨i,he⟩,_⟩ := hs
  rw [track_le _ _ p,← he]
  exact hl i

end Photo
end AH.Census.Group
