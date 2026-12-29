module

public import Pairing.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conservation of spin difference forces nonbranching directed lines -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wire

variable {n : ℕ} {X I W : Type} (r : Rays n X W) [AddCommGroup X] (δ : I → X)

def prev (z : Node n X) : Node n X := (z.1-1,z.2)
def horizontal (i : (Edge n X I W)) : Prop := match i with
  | .inl _ => False
  | .inr _ => True

structure Traffic (H : Finset (Edge n X I W)) (q : (Node n X) → ℝ) : Prop where
  only : ∀ i ∈ H, horizontal i
  hi : Set.InjOn (dst r δ) H
  ho : Set.InjOn (src (I := I) r) H
  values : ∀ z, q z = -1 ∨ q z = 0 ∨ q z = 1
  hit : ∀ i ∈ H, q (dst r δ i) - q (prev (dst r δ i)) = 1
  emit : ∀ i ∈ H, q (prev (src r i)) - q (src r i) = 1
  rest : ∀ z, q z = q (prev z) ∨ (∃ i ∈ H, dst r δ i = z) ∨ ∃ i ∈ H, src r i = z

variable [Fintype X] [Fintype I] [Fintype W]

def tracks (H : Finset (Edge n X I W)) (q : (Node n X) → ℝ) : Finset (Edge n X I W) :=
  H ∪ univ.filter (fun i => match i with
    | .inl (z,s) => q z = sign s
    | .inr _ => False)

omit [AddCommGroup X] in
theorem original {H : Finset (Edge n X I W)} {q : (Node n X) → ℝ} : H ⊆ tracks H q := subset_union_left

variable {r δ} {H : Finset (Edge n X I W)} {q : (Node n X) → ℝ} (h : Traffic r δ H q)
include h

theorem vert_mem (z : (Node n X)) (s : Bool) : vert z s ∈ tracks H q ↔ q z = sign s := by
  have hn : vert z s ∉ H := fun e => h.only _ e
  simp [tracks,hn]

omit [AddCommGroup X] h in
theorem horizontal_mem {i : (Edge n X I W)} (he : horizontal i) : i ∈ tracks H q ↔ i ∈ H := by
  rcases i with ⟨z,s⟩|i
  · exact False.elim he
  simp [tracks]

theorem in_cases {i : (Edge n X I W)} (hi : i ∈ tracks H q) {z : (Node n X)} (he : dst r δ i = z) :
    (i = enter z false ∧ q (prev z) = 1) ∨ (i = enter z true ∧ q z = -1) ∨
      (i ∈ H ∧ q z - q (prev z) = 1) := by
  rcases i with ⟨y,s⟩|i
  · have e := enter_dst r δ y s
    rw [he] at e
    change vert y s ∈ tracks H q at hi
    rw [← e] at hi
    cases s
    · exact .inl ⟨e.symm,(vert_mem h (prev z) false).mp hi⟩
    exact .inr (.inl ⟨e.symm,(vert_mem h z true).mp hi⟩)
  have hm := (horizontal_mem (H := H) (q := q) (i := Sum.inr i) trivial).mp hi
  exact .inr (.inr ⟨hm,he ▸ h.hit _ hm⟩)

theorem out_cases {i : (Edge n X I W)} (hi : i ∈ tracks H q) {z : (Node n X)} (he : src r i = z) :
    (i = leave z false ∧ q z = 1) ∨ (i = leave z true ∧ q (prev z) = -1) ∨
      (i ∈ H ∧ q (prev z) - q z = 1) := by
  rcases i with ⟨y,s⟩|i
  · have e := leave_src (I := I) r y s
    rw [he] at e
    change vert y s ∈ tracks H q at hi
    rw [← e] at hi
    cases s
    · exact .inl ⟨e.symm,(vert_mem h z false).mp hi⟩
    exact .inr (.inl ⟨e.symm,(vert_mem h (prev z) true).mp hi⟩)
  have hm := (horizontal_mem (H := H) (q := q) (i := Sum.inr i) trivial).mp hi
  exact .inr (.inr ⟨hm,he ▸ h.emit _ hm⟩)

omit [Fintype X] [Fintype I] [Fintype W] in
theorem step_rel (z : (Node n X)) :
    q z = q (prev z) ∨ q z - q (prev z) = 1 ∨ q (prev z) - q z = 1 := by
  rcases h.rest z with e|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact .inl e
  · exact .inr (.inl (h.hit i hi))
  exact .inr (.inr (h.emit i hi))

omit [Fintype X] [Fintype I] [Fintype W] in
theorem extremes (z : (Node n X)) : -1 ≤ q z ∧ q z ≤ 1 := by
  rcases h.values z with e|e|e <;> rw [e] <;> norm_num

theorem flow_inj : Set.InjOn (dst r δ) (tracks H q) := by
  intro i hi j hj e
  let z := dst r δ j
  have h1 := extremes h z
  have h2 := extremes h (prev z)
  have h3 := step_rel h z
  rcases in_cases h hi (z := z) e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases in_cases h hj (z := z) rfl with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    first | exact a.trans c.symm | exact h.hi a c e | rcases h3 with w|w|w <;> linarith

theorem flow_inj' : Set.InjOn (src (I := I) r) (tracks H q) := by
  intro i hi j hj e
  let z := src r j
  have h1 := extremes h z
  have h2 := extremes h (prev z)
  have h3 := step_rel h z
  rcases out_cases h hi (z := z) e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases out_cases h hj (z := z) rfl with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    first | exact a.trans c.symm | exact h.ho a c e | rcases h3 with w|w|w <;> linarith

end AH.Wire
