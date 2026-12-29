module

public import Pairing.PhotoLocal
public import Pairing.PhotoTotal
public import Pairing.BandDistance
public import Pairing.GasRim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How far an edit can affect an occupation or a directed contact -/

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
local notation "𝓒" => Set.range (position M A)
local notation "𝓥" => Fin (side n)

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

def switched (T T' : Record X (side n)) (x : X) (v : 𝓥) :=
  ∃ p, T v = some (x,p) ∧ T' v ≠ some (x,p)

omit [Fintype X] [AddCommGroup X] in
theorem conflict (g : sameClock T T') (hx : ¬ unchanged T T' x u L) :
    ∃ v, near L u v ∧ switched T T' x v := by
  by_contra he
  apply hx
  intro v hv p
  have hh (q : Bool) (hq : T v = some (x,q)) : T' v = some (x,q) :=
    of_not_not fun hn => he ⟨v,hv,q,hq,hn⟩
  refine ⟨hh p,fun hw => ?_⟩
  obtain ⟨q,hq⟩ := (g v x).mpr ⟨p,hw⟩
  exact hq.trans ((hh q hq).symm.trans hw)

def adjacent (δ : I → X) (x y : X) := x = y ∨ nextTo δ x y

omit [Fintype X] [Fintype I] in
theorem reverse (h : nextTo δ x y) : nextTo δ y x := by
  obtain ⟨j,rfl,rfl⟩ := h
  exact ⟨rev j,(src_rev ..).symm,(dst_rev ..).symm⟩

omit [Fintype X] [Fintype I] in
theorem adjacent.present {J C : Type} {e : J ↪ X} {F : J → C} {c : C}
    (h : adjacent δ x y) (hx : Field.Interior e δ F c x) : Field.Present e F c y := by
  rcases h with rfl|he
  · exact hx.1
  obtain ⟨a,ha⟩ := near_src (reverse he)
  exact ha ▸ hx.2 a

def affected (δ : I → X) (T T' : Record X (side n)) (L : ℕ) (x : X) (u : 𝓥) :=
  ∃ y, ¬ unchanged T T' y u L ∧ adjacent δ y x

omit [Fintype X] [Fintype I] in
theorem affected.here (h : ¬ unchanged T T' x u L) : affected δ T T' L x u :=
  ⟨x,h,.inl rfl⟩

theorem gate_close (ht : z₀) (hl : 0 < L) (hv : near L u v) (he : adjacent δ y x) :
    close δ T L (gate I x u) (pinSlot X I v,y) := by
  have hx := Beacon.age_phase T (gate I x u)
  have hy := age_stamp I T v y
  have hz : Beacon.stageAt (gate I x u).1 = u.val := Beacon.stage_clock ..
  rw [hz] at hx
  unfold near at hv
  refine ⟨?_,by omega,by omega⟩
  rcases he with rfl|⟨a,ha,hb⟩
  · exact .inl rfl
  exact .inr ⟨.inl a,.inr ⟨ha,hb⟩⟩

theorem column_of_deep {χ : Node X I (side n) → ℝ} {k : ℕ}
    (ht : z₀) (hl : 0 < L) (g : sameClock T T') (hv : changesIn I T T' χ)
    (hp : deep δ T (origin M A) (position M A) L k χ)
    (hx : affected δ T T' L x u) : gate I x u ∈ 𝓒 := by
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨v,hn,p,h₁,h₂⟩ := conflict g hy
  obtain ⟨f,hf,hz,hh⟩ := hp _ (hv v y p h₁ h₂)
  have h := (gate_close ht hl hn he).radius_le hf (pinSlot X I v,y)
  rw [centered hz] at h
  exact (hh _ (h.trans (Nat.add_le_add_right (Nat.zero_le _) _))).2

end Photo
end AH.Census.Group
