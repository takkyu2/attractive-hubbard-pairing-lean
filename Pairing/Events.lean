module

public import Pairing.Schedule
import Mathlib.Tactic.Linarith

/-! # Spin-difference lines with many prescribed times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire.Many
variable {n : ℕ} {X I W : Type} (r : Rays n X W) (M : Finset (Coord n))

def depart (i : W) := (r.first i,r.sink i)
def arrive (i : W) := (r.last i,r.source i)

structure Setup : Prop where
  first : ∀ i, r.first i ∈ M
  last : ∀ i, r.last i ∈ M
  inj₁ : Function.Injective (depart r)
  inj₂ : Function.Injective (arrive r)
  distinct : ∀ i j, depart r i ≠ arrive r j

def delta (z : Node n X) := indicator (depart r) z - indicator (arrive r) z

variable [Fintype X] [AddCommGroup X]

structure Flow (δ : I → X) (α : Schedule n X I) (f : Path n X) : Prop where
  set : Setup r M
  quiet : ∀ t ∈ M, α t = none
  event : ∀ t ∈ M, ∀ z, spin z (f (t-1)) - spin z (f t) = delta r (t,z)
  stays : ∀ t, t ∉ M → α t = none → ∀ z, spin z (f t) = spin z (f (t-1))
  moves : ∀ t x j, α t = some (x,j) → ∀ z,
    spin z (f (t-1)) - spin z (f t) = pin z x - pin z (near δ x j.1)

variable {r M} {δ : I → X} {α : Schedule n X I} {f : Path n X} (k : Flow r M δ α f)
include k

theorem Flow.sink (i : W) :
    spin (r.sink i) (f (r.first i - 1)) - spin (r.sink i) (f (r.first i)) = 1 := by
  have h : depart r i ∉ Set.range (arrive r) := by
    rintro ⟨j,hj⟩
    exact k.set.distinct i j hj.symm
  rw [k.event _ (k.set.first i),delta]
  change indicator (depart r) (depart r i) - indicator (arrive r) (depart r i) = _
  simp [indicator,h]

theorem Flow.source (i : W) :
    spin (r.source i) (f (r.last i)) - spin (r.source i) (f (r.last i - 1)) = 1 := by
  have h : arrive r i ∉ Set.range (depart r) := by
    rintro ⟨j,hj⟩
    exact k.set.distinct j i hj
  rw [← neg_sub,k.event _ (k.set.last i),delta]
  change -(indicator (depart r) (arrive r i) - indicator (arrive r) (arrive r i)) = _
  simp [indicator,h]

variable [Fintype I] [Fintype W]

theorem inj_in : Set.InjOn (Wire.dst r δ) (active (W := W) α : Set (Edge n X I W)) := by
  intro i hi j hj h
  change i ∈ active α at hi
  change j ∈ active α at hj
  rw [mem_active] at hi hj
  rcases i with ⟨_,_⟩|⟨⟨t,x⟩,m⟩|i <;> rcases j with ⟨_,_⟩|⟨⟨u,y⟩,l⟩|j <;>
    simp only [uses,Wire.dst,Prod.mk.injEq] at hi hj h
  · obtain ⟨rfl,_⟩ := h
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    rw [hj.1,hj.2]
  · rw [h.1,k.quiet _ (k.set.last _)] at hi; contradiction
  · rw [← h.1,k.quiet _ (k.set.last _)] at hj; contradiction
  rw [k.set.inj₂ (Prod.ext h.1 h.2)]

theorem inj_out : Set.InjOn (Wire.src (I := I) r) (active (W := W) α : Set (Edge n X I W)) := by
  intro i hi j hj h
  change i ∈ active α at hi
  change j ∈ active α at hj
  rw [mem_active] at hi hj
  rcases i with ⟨_,_⟩|⟨⟨t,x⟩,m⟩|i <;> rcases j with ⟨_,_⟩|⟨⟨u,y⟩,l⟩|j <;>
    simp only [uses,Wire.src,Prod.mk.injEq] at hi hj h
  · obtain ⟨rfl,_⟩ := h
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    rw [hj.1,hj.2]
  · rw [h.1,k.quiet _ (k.set.first _)] at hi; contradiction
  · rw [← h.1,k.quiet _ (k.set.first _)] at hj; contradiction
  rw [k.set.inj₁ (Prod.ext h.1 h.2)]

theorem rest (z : Node n X) :
    current f z = current f (prev z) ∨ (∃ i ∈ active α, dst r δ i = z) ∨
      ∃ i ∈ active α, src r i = z := by
  rcases z with ⟨t,x⟩
  change spin x (f t) = spin x (f (t-1)) ∨ _
  by_cases ht : t ∈ M
  · by_cases h : (t,x) ∈ Set.range (depart r)
    · obtain ⟨i,hi⟩ := h
      exact .inr (.inr ⟨jumper i,jump_active ..,hi⟩)
    by_cases h' : (t,x) ∈ Set.range (arrive r)
    · obtain ⟨i,hi⟩ := h'
      exact .inr (.inl ⟨jumper i,jump_active ..,hi⟩)
    have he := k.event t ht x
    rw [delta,indicator,indicator,ite_eq_right h,ite_eq_right h',sub_self] at he
    exact .inl (sub_eq_zero.mp he).symm
  rcases h : α t with _|⟨y,j⟩
  · exact .inl (k.stays t ht h x)
  have he : sideway (t,y) j ∈ active (W := W) α := (mem_active ..).mpr h
  by_cases hx : y = x
  · exact .inr (.inr ⟨_,he,Prod.ext rfl hx⟩)
  by_cases hy : near δ y j.1 = x
  · exact .inr (.inl ⟨_,he,Prod.ext rfl hy⟩)
  have hm := k.moves _ _ _ h x
  simp only [pin,ite_eq_right hx,ite_eq_right hy,sub_zero] at hm
  exact .inl (sub_eq_zero.mp hm).symm

theorem traffic (hs : Simple δ) : Traffic r δ (active α) (current f) := by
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
    exact k.source i
  intro i hi
  rw [mem_active] at hi
  rcases i with _|⟨⟨t,x⟩,j⟩|i
  · exact False.elim hi
  · have he := k.moves t x j hi x
    simp only [pin,ite_eq_right (hs.distinct δ x j.1),sub_zero] at he
    exact he
  exact k.sink i

end AH.Wire.Many
