module

public import Pairing.Renewal

/-! # The first cut strictly after a starting position -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable (H : ℕ → Prop) (m i : ℕ)

def endpoints := insert m (((range m).filter fun j => i ≤ j ∧ H j).image Nat.succ)

def finish := (endpoints H m i).min' (insert_nonempty ..)

def span := finish H m i - i

theorem end_mem : finish H m i = m ∨
    ∃ j, j < m ∧ i ≤ j ∧ H j ∧ j+1 = finish H m i := by
  have hh := min'_mem (endpoints H m i) (insert_nonempty ..)
  rcases mem_insert.mp hh with he|he
  · exact .inl he
  obtain ⟨j,hj,h⟩ := mem_image.mp he
  obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hj
  exact .inr ⟨j,mem_range.mp hl,h₁,h₂,h⟩

theorem end_le : finish H m i ≤ m := min'_le _ _ (mem_insert_self ..)

variable {H m i} {j : ℕ}

theorem first (hi : i ≤ j) (hj : j < m) (hh : H j) : finish H m i ≤ j+1 :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr
    ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hi,hh⟩,rfl⟩))

theorem end_gt (H : ℕ → Prop) (hi : i < m) : i < finish H m i := by
  rcases end_mem H m i with he|⟨j,_,hj,_,he⟩ <;> omega

theorem span_le (H : ℕ → Prop) (m i : ℕ) : span H m i ≤ m - i := by
  unfold span
  exact Nat.sub_le_sub_right (end_le H m i) i

theorem span_zero (H : ℕ → Prop) (m : ℕ) : span H m m = 0 :=
  Nat.eq_zero_of_le_zero ((span_le H m m).trans (Nat.sub_self _).le)

theorem span_step (H : ℕ → Prop) (hi : i < m) :
    span H m i = if H i then 1 else 1 + span H m (i+1) := by
  have hh := end_gt H hi
  unfold span
  split
  · rename_i h
    have := first le_rfl hi h
    omega
  rename_i h
  have h₁ : finish H m i ≤ finish H m (i+1) := by
    rcases end_mem H m (i+1) with he|⟨j,hj,h₀,hj',he⟩
    · rw [he]; exact end_le ..
    rw [← he]
    exact first (by omega) hj hj'
  have h₂ : finish H m (i+1) ≤ finish H m i := by
    rcases end_mem H m i with he|⟨j,hj,h₀,hj',he⟩
    · rw [he]; exact end_le ..
    have hn : i ≠ j := by rintro rfl; contradiction
    rw [← he]
    exact first (by omega) hj hj'
  omega

end AH.Renewal
