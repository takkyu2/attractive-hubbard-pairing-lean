module

public import Pairing.MosaicDiameter
public import Pairing.WideWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Edges and coarse labels near the boundary of a cell disk -/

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
local notation "𝑎₅" => area 𝜋₅ d
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}
local notation "𝕹₈" => (fun i : ↥S => 𝑎₅ B (Subtype.val i))

def rimLabels (δ : I → X) (m k z y : ℕ) (V : Finset X) :=
  slab m k z y (incidentSites δ (Finset.image (Parcel.home V) (sites (fun _ => ()) ())))

omit [NeZero w] [Fintype I] in
theorem parcels (h : 𝑮₅) (hs : farSet d B S) :
    Parcel.Separate δ 𝕹₈ := by
  refine ⟨fun i j hi => regions_disjoint A.measure hs i j hi,?_⟩
  intro i j x hx y hy b h₁ h₂
  by_contra he
  have ht := (area_sep A.measure hs i j he hx hy).not_ge
  apply ht
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact (A.measure.self _).le.trans (Nat.zero_le _)
  · exact (A.measure.symm ..).trans_le (A.step G o h _ _ ⟨b,rfl,rfl⟩)
  · exact A.step G o h _ _ ⟨b,rfl,rfl⟩
  exact (A.measure.self _).le.trans (Nat.zero_le _)

omit [Fintype X] [NeZero w] in
theorem cell_distance (h : 𝑮₅) (x y : X) : d (𝜋₅ x) (𝜋₅ y) ≤ separation G x y := by
  have hw := h.pos
  exact A.coarse G o h (miles_inBox G (x := y-x) le_rfl)
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hw))

omit [NeZero w] in
theorem rim_near (h : 𝑮₅) {p : Label m' X}
    (hp : p ∈ rimLabels δ m' k' d₀ r₀ (𝑎₅ B c)) : d (𝜋₅ p.2) c ≤ B+1 := by
  have hn (a : Sweep.Index X I) : d (𝜋₅ (Sweep.tail δ a)) (𝜋₅ (Sweep.head δ a)) ≤ 1 := by
    cases a with
    | inl e => exact A.step G o h _ _ ⟨e,rfl,rfl⟩
    | inr _ => exact (A.measure.self _).le.trans (Nat.zero_le _)
  have hy (x : X) (hx : x ∈ Finset.image (Parcel.home (𝑎₅ B c)) (sites (fun _ => ()) ())) :
      d (𝜋₅ x) c ≤ B := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact in_area.mp z.property
  rcases mem_union.mp (mem_product.mp hp).2 with hl|hr
  · obtain ⟨a,ha,he⟩ := mem_image.mp hl
    rw [← he,add_comm B]
    exact (A.measure.tri _ _ _).trans (Nat.add_le_add (hn a) (hy _ (mem_filter.mp ha).2))
  obtain ⟨a,ha,he⟩ := mem_image.mp hr
  rw [← he,add_comm B]
  exact (A.measure.tri _ _ _).trans (Nat.add_le_add
    ((A.measure.symm ..).trans_le (hn a)) (hy _ (mem_filter.mp ha).2))

end Atlas

end AH.Mosaic
