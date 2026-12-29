module

public import Pairing.ClockSlide
public import Pairing.RideClose

/-! # Two overlapping time partitions measure every gap across the original seams -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {B : Type} [Fintype B] {S : Finset (Coord n)} {D : B → Bin n}
  {b : Bin n} {q L K h : ℕ} {v u w : Fin (side n)}
local notation "𝒮" => (slideTime S (2*L))

variable {X I J C : Type} {W : Finset X} {e : J ↪ X} {F : J → C} {c : C}
  {T : Record X (side n)} {x : X} {j : J}
local notation "𝒫₀" => (projected e S T)
local notation "𝒫₁" => (projected e 𝒮 T)

theorem Bin.later_stage {k : ℕ} (hc : (b.stage k).val + q < side n) :
    ((b.later q).stage k).val = (b.stage k).val + q := by
  rw [show (b.later q).stage k = (Wire.zIndex n).symm ((b.later q).slot k) by rfl,
    later_slot, slot_val b,← Nat.cast_add]
  exact ZMod.val_natCast_of_lt hc

theorem Ribbon.overlap (a : Ribbon S D L) (hn : ∀ i, 4*L ≤ (D i).len) (hj : F j = c)
    (h₀ : ∀ i, frequent F c (D i) 𝒫₀ L)
    (h₁ : ∀ i, frequent F c ((D i).later (2*L)) 𝒫₁ L) : closeMarks S T L (e j) := by
  intro u' w' hu _ hh
  obtain ⟨i,k,hk,rfl⟩ := a.member hu
  rw [a.straight i k hk] at hh
  by_cases ht : k+2*L ≤ (D i).len
  · obtain ⟨l,p,hl,hr,hp⟩ := h₀ i j hj k ht
    refine ⟨_,_,?_,?_,(projected_mark (a.fill.1.sub _) hp.1).mp hp⟩
    · rw [Fin.le_def,a.straight i k hk,a.straight i l hp.1]
      omega
    rw [Fin.lt_def,a.straight i l hp.1]
    omega
  have ho := hn i
  have ht' : k-2*L+2*L ≤ ((D i).later (2*L)).len := by change _ ≤ (D i).len; omega
  obtain ⟨l,p,hl,hr,hp⟩ := h₁ i j hj (k-2*L) ht'
  have hl' : l < (D i).len := hp.1
  have hs : ((D i).stage l).val+2*L < side n := by
    rw [a.straight i l hl']
    omega
  have hv := (projected_mark ((a.fill.1.slide (2*L)).sub i) hp.1).mp hp
  refine ⟨_,_,?_,?_,hv⟩
  · rw [Fin.le_def,Bin.later_stage hs,a.straight i k hk,a.straight i l hl']
    omega
  rw [Fin.lt_def,Bin.later_stage hs,a.straight i l hl']
  omega

end AH.Census.Group
