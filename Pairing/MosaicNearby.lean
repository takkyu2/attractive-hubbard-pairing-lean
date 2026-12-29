module

public import Pairing.MosaicBuffer
public import Pairing.HitchSolo
public import Pairing.PairDues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The complete physical trip stays within one coarse step of its origin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

open Passage
variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → ℕ} {d₂ : B₂ → ℕ}
    {p₁ p₂ : Trip X B₁ B₂ I}

def nearTrip (π : X → C) (d : C → C → ℕ) (δ : I → X) (d₁ : B₁ → ℕ)
    (d₂ : B₂ → ℕ) (x : X) (p : Trip X B₁ B₂ I) :=
  (∀ k, d (π x) (π (site δ d₁ x p.2.2.1 k)) ≤ 1) ∧
  (∀ k, d (π x) (π (site δ d₂ p.2.1 p.2.2.2 k)) ≤ 1)

omit [Fintype X] [Fintype I] [NeZero w] in
theorem nearby_of_short (h : 𝑮₅) (hu : 0 ≤ R) (hr : R+R ≤ (4*w:ℕ))
    (hp : shortTrip d₁ R p₁.2.2.1) (hq : shortTrip d₂ R p₁.2.2.2)
    (hm : x + dest δ p₁.2.2.1 = p₁.2.1) : nearTrip 𝜋₅ d δ d₁ d₂ x p₁ := by
  constructor
  · intro k
    refine A.coarse G o h (R := R) ?_ (by rw [Nat.one_mul]; exact (le_add_of_nonneg_right hu).trans hr)
    rw [site,add_sub_cancel_left]
    exact hp.box G (before_mem d₁ k)
  intro k
  refine A.coarse G o h (R := R+R) ?_ (by rwa [Nat.one_mul])
  rw [site,← hm,add_assoc,add_sub_cancel_left]
  exact (hp.last G).add G (hq.box G (before_mem d₂ k))

omit [Fintype X] [Fintype I] [NeZero w] in
theorem joint_far (h : 𝑮₅) (hl : 3 < d (𝜋₅ x) (𝜋₅ y))
    (hp : nearTrip 𝜋₅ d δ d₁ d₂ x p₁) (hq : nearTrip 𝜋₅ d δ d₁ d₂ y p₂) :
    joint δ d₁ d₂ x y p₁ p₂ := by
  have h₀ {u v : X} (hu : d (𝜋₅ x) (𝜋₅ u) ≤ 1) (hv : d (𝜋₅ y) (𝜋₅ v) ≤ 1) :
      u ≠ v ∧ ¬nextTo δ u v := by
    have hn (he : d (𝜋₅ u) (𝜋₅ v) ≤ 1) : False :=
      hl.not_ge ((A.measure.tri _ _ _).trans (Nat.add_le_add
        ((A.measure.tri _ _ _).trans (Nat.add_le_add hu he))
        ((A.measure.symm ..).trans_le hv)))
    exact ⟨fun he => hn (by rw [he,A.measure.self]; omega),
      fun he => hn (A.step G o h _ _ he)⟩
  exact ⟨(Passage.apart.free (fun k l => h₀ (hp.1 k) (hq.1 l)) (fun _ => 0)).1,
    (Passage.apart.free (fun k l => h₀ (hp.2 k) (hq.2 l)) (fun _ => 0)).1⟩

end Atlas

end AH.Mosaic
