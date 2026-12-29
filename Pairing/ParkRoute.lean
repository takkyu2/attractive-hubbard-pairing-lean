module

public import Pairing.ParkOrder
import Mathlib.Tactic.Abel

/-! # The new site is connected to its requester by already occupied sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

theorem approach (h : z ≠ x) :
    ∃ y, dist z y < dist z x ∧ dist y x ≤ 1 := by
  obtain ⟨i,j,hi,hj,hx⟩ := spot_surj (le_refl (dist z x))
  have hd : 0 < dist z x := by
    by_contra! hn
    rw [show i = 0 by omega,show j = 0 by omega,spot_origin] at hx
    exact h hx
  obtain ⟨a,hai,ha⟩ : ∃ a : ℤ, a.natAbs ≤ dist z x-1 ∧ (i-a).natAbs ≤ 1 := by
    refine ⟨if 0 < i then i-1 else if i < 0 then i+1 else 0,?_⟩
    split_ifs <;> omega
  obtain ⟨b,hbj,hb⟩ : ∃ b : ℤ, b.natAbs ≤ dist z x-1 ∧ (j-b).natAbs ≤ 1 := by
    refine ⟨if 0 < j then j-1 else if j < 0 then j+1 else 0,?_⟩
    split_ifs <;> omega
  refine ⟨spot z a b,(spot_dist z hai hbj).trans_lt (by omega),?_⟩
  have he : spot (spot z a b) (i-a) (j-b) = x := by
    rw [spot,spot,add_assoc,← map_add]
    rw [show ((a,b) : ℤ × ℤ)+(i-a,j-b) = (i,j) by ext <;> simp]
    exact hx
  exact he ▸ spot_dist (spot z a b) ha hb

def stable (U P : Finset (Site n)) :=
  ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 → (x ∈ P ↔ y ∈ P)

theorem stable.down (h : stable U P) (hs : A ⊆ U) : stable A P :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem stable.path (h : stable U P) (hx : x ∈ U)
    (ha : ∀ y, dist z y < dist z x → y ∈ U) : z ∈ P ↔ x ∈ P := by
  induction hn : dist z x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases he : z = x
    · rw [he]
    obtain ⟨y,hy,ha'⟩ := approach he
    exact (ih _ (hy.trans_eq hn) (ha y hy) (fun a h' => ha a (h'.trans hy)) rfl).trans
      (h y (ha y hy) x hx ha')

theorem stable.all (h : stable univ P) (z x : Site n) : z ∈ P ↔ x ∈ P :=
  h.path (mem_univ _) fun _ _ => mem_univ _

theorem stable.added (h : stable (seat z A) P) (hx : x ∈ seat z A) (ha : x ∉ A) :
    z ∈ P ↔ x ∈ P := by
  have he := (seat_mem.mp hx).resolve_left ha
  exact h.path hx fun y hy => grow _ _ (by
    by_contra hn
    exact (earlier hy).not_ge (he _ hn))

end AH.Park
