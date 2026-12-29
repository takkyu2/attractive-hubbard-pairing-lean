module

public import Pairing.Follow
public import Pairing.ElectronStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal edges of a history and charge constraints at the two insertions -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Wire
variable {n : ℕ} {X I W : Type}

abbrev Schedule (n : ℕ) (X I : Type) := Coord n → Option (X × Move I)
abbrev Path (n : ℕ) (X : Type) := Coord n → Fock X

def uses (α : Schedule n X I) : Edge n X I W → Prop
  | .inl _ => False
  | .inr (.inl ((t,x),m)) => α t = some (x,m)
  | .inr (.inr _) => True

def indicator (s : W → X) (x : X) : ℝ := if x ∈ Set.range s then 1 else 0

variable [Fintype X] [Fintype I] [Fintype W]

def active (α : Schedule n X I) : Finset (Edge n X I W) := univ.filter (uses α)
def current (f : Path n X) (z : Node n X) := spin z.2 (f z.1)

theorem mem_active (α : Schedule n X I) (e : Edge n X I W) :
    e ∈ active α ↔ uses α e := by simp only [active,mem_filter,mem_univ,true_and]

theorem jump_active (α : Schedule n X I) (i : W) : jumper i ∈ active α :=
  (mem_active ..).mpr trivial

theorem prescribed (α : Schedule n X I) (f : Path n X) :
    initialSet n X I W ⊆ tracks (active α) (current f) := by
  apply Subset.trans _ original
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact jump_active ..

variable [AddCommGroup X] {r : Pins n X W} {δ : I → X} {α : Schedule n X I} {f : Path n X}

structure Rule (r : Pins n X W) (δ : I → X) (α : Schedule n X I) (f : Path n X) : Prop where
  init : α r.first = none
  fin : α r.last = none
  sink : ∀ z, spin z (f (r.first-1)) - spin z (f r.first) = indicator r.sink z
  source : ∀ z, spin z (f r.last) - spin z (f (r.last-1)) = indicator r.source z
  stays : ∀ t, t ≠ r.first → t ≠ r.last → α t = none → ∀ z, spin z (f t) = spin z (f (t-1))
  moves : ∀ t x j, α t = some (x,j) → ∀ z,
    spin z (f (t-1)) - spin z (f t) = pin z x - pin z (near δ x j.1)

variable (k : Rule r δ α f)
include k

theorem inj_in : Set.InjOn (dst r.rays δ) (active (W := W) α : Set (Edge n X I W)) := by
  intro i hi j hj h
  change i ∈ active α at hi
  change j ∈ active α at hj
  rw [mem_active] at hi hj
  rcases i with ⟨_,_⟩|⟨⟨t,x⟩,m⟩|i <;> rcases j with ⟨_,_⟩|⟨⟨u,y⟩,l⟩|j <;>
    simp only [uses,dst,Prod.mk.injEq,Pins.rays] at hi hj h
  · obtain ⟨rfl,_⟩ := h
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    rw [hj.1,hj.2]
  · rw [h.1,k.fin] at hi; contradiction
  · rw [← h.1,k.fin] at hj; contradiction
  rw [r.inj₂ h.2]

theorem inj_out : Set.InjOn (src (I := I) r.rays) (active (W := W) α : Set (Edge n X I W)) := by
  intro i hi j hj h
  change i ∈ active α at hi
  change j ∈ active α at hj
  rw [mem_active] at hi hj
  rcases i with ⟨_,_⟩|⟨⟨t,x⟩,m⟩|i <;> rcases j with ⟨_,_⟩|⟨⟨u,y⟩,l⟩|j <;>
    simp only [uses,src,Prod.mk.injEq,Pins.rays] at hi hj h
  · obtain ⟨rfl,_⟩ := h
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    rw [hj.1,hj.2]
  · rw [h.1,k.init] at hi; contradiction
  · rw [← h.1,k.init] at hj; contradiction
  rw [r.inj₁ h.2]

theorem rest (z : Node n X) :
    current f z = current f (prev z) ∨ (∃ i ∈ active α, dst r.rays δ i = z) ∨
      ∃ i ∈ active α, src r.rays i = z := by
  rcases z with ⟨t,x⟩
  change spin x (f t) = spin x (f (t-1)) ∨ _
  by_cases ht : t = r.first
  · subst t
    by_cases h : x ∈ Set.range r.sink
    · obtain ⟨i,rfl⟩ := h
      exact .inr (.inr ⟨jumper i,jump_active ..,rfl⟩)
    exact .inl (sub_eq_zero.mp ((k.sink x).trans (ite_eq_right h))).symm
  by_cases hu : t = r.last
  · subst t
    by_cases h : x ∈ Set.range r.source
    · obtain ⟨i,rfl⟩ := h
      exact .inr (.inl ⟨jumper i,jump_active ..,rfl⟩)
    exact .inl (sub_eq_zero.mp ((k.source x).trans (ite_eq_right h)))
  rcases h : α t with _|⟨y,j⟩
  · exact .inl (k.stays t ht hu h x)
  have he : sideway (t,y) j ∈ active (W := W) α := (mem_active ..).mpr h
  by_cases hx : y = x
  · exact .inr (.inr ⟨_,he,Prod.ext rfl hx⟩)
  by_cases hy : near δ y j.1 = x
  · exact .inr (.inl ⟨_,he,Prod.ext rfl hy⟩)
  have hm := k.moves _ _ _ h x
  simp only [pin,ite_eq_right hx,ite_eq_right hy,sub_zero] at hm
  exact .inl (sub_eq_zero.mp hm).symm

theorem traffic (hs : Simple δ) : Traffic r.rays δ (active α) (current f) := by
  refine ⟨?_,inj_in k,inj_out k,fun z => spin_values _ _,?_,?_,rest k⟩
  · intro i hi
    rw [mem_active] at hi
    rcases i with _|_ <;> trivial
  · intro i hi
    rw [mem_active] at hi
    rcases i with _|⟨⟨t,x⟩,j⟩|i
    · exact False.elim hi
    · have he := k.moves t x j hi (near δ x j.1)
      simp only [pin,ite_eq_right (hs.distinct δ x j.1).symm] at he
      exact (by rw [← neg_sub,he]; norm_num :
        spin (near δ x j.1) (f t) - spin (near δ x j.1) (f (t-1)) = 1)
    exact (k.source _).trans (ite_eq_left (Set.mem_range_self i))
  intro i hi
  rw [mem_active] at hi
  rcases i with _|⟨⟨t,x⟩,j⟩|i
  · exact False.elim hi
  · have he := k.moves t x j hi x
    simp only [pin,ite_eq_right (hs.distinct δ x j.1),sub_zero] at he
    exact he
  exact (k.sink _).trans (ite_eq_left (Set.mem_range_self i))

end AH.Wire
