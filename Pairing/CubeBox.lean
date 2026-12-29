module

public import Pairing.RouteAverage
import Mathlib.Tactic.Linarith

/-! # A bounded degree graph for locating shared obstacles on two lifted planes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

abbrev Cell (n : ℕ) := Site n × Coord n

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

def vertical (i j : Coord n) := dist (i,0) (j,0)

def gap (x y : Cell n) := max (dist x.1 y.1) (vertical x.2 y.2)

@[simp] theorem self (x : Cell n) : gap x x = 0 := by simp [gap,vertical]

theorem reverse (x y : Cell n) : gap x y = gap y x := by
  rw [gap,gap,vertical,vertical,dist_symm x.1,dist_symm (x.2,_)]

theorem triangle (x y z : Cell n) : gap x z ≤ gap x y + gap y z := by
  have h₁ := dist_tri x.1 y.1 z.1
  have h₂ := dist_tri (x.2,0) (y.2,0) (z.2,0)
  unfold gap vertical
  omega

def ball (x : Cell n) (r : ℕ) := univ.filter fun y => gap x y ≤ r

@[simp] theorem inside : y ∈ ball x r ↔ gap x y ≤ r := by simp [ball]

theorem ball_card (x : Cell n) (r : ℕ) : (ball x r).card ≤ (2*r+1)^4 := by
  let f := fun y : Cell n => (y.1,(y.2,(0 : Coord n)))
  have hi : Injective f := fun a b h =>
    Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hs : (ball x r).image f ⊆ disk x.1 r ×ˢ disk (x.2,0) r := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have he := max_le_iff.mp (inside.mp hy)
    exact mem_product.mpr ⟨mem_disk.mpr he.1,mem_disk.mpr he.2⟩
  rw [← card_image_of_injective _ hi]
  apply (card_le_card hs).trans
  rw [card_product,show (4:ℕ) = 2+2 by rfl,pow_add]
  exact Nat.mul_le_mul (disk_card ..) (disk_card ..)

def stable (U P : Finset (Cell n)) :=
  ∀ x ∈ U, ∀ y ∈ U, gap x y ≤ 16 → (x ∈ P ↔ y ∈ P)

theorem stable.down (h : stable U P) (hs : A ⊆ U) : stable A P :=
  fun x hx y hy => h x (hs hx) y (hs hy)

end AH.Cubic
