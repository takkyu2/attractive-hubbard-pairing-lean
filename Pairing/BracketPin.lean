module

public import Pairing.SeenSpan

/-! # The whole rectangle between the first and last observed pins is included -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore


abbrev FineTime (n : ℕ) (X I : Type) [Fintype X] [Fintype I] :=
  Stamp (side n) (Sweep.width X I)

def bracket (I : Type) [Fintype I] (S : Finset (Coord n)) (T : Record X (side n)) (x : X)
    (z : FineTime n X I) :=
  ∃ v w p q, Wire.zIndex n v ∈ S ∧ Wire.zIndex n w ∈ S ∧ T v = some (x,p) ∧ T w = some (x,q) ∧
    pinSlot X I v < z ∧ z < pinSlot X I w

variable {z : FineTime n X I}

theorem Ribbon.limits (a : Ribbon S D L) (x : X)
    (hv : Wire.zIndex n v ∈ S) (hw : Wire.zIndex n w ∈ S)
    (hp : T v = some (x,p)) (hq : T w = some (x,q))
    (hl : pinSlot X I v < z) (hr : z ≤ pinSlot X I w) :
    ∃ v' w' p' q', v' < w' ∧ deserted T x v' w' ∧ T v' = some (x,p') ∧ T w' = some (x,q') ∧
      Wire.zIndex n v' ∈ S ∧ Wire.zIndex n w' ∈ S ∧ pinSlot X I v' < z ∧ z ≤ pinSlot X I w' := by
  let A := univ.filter fun i => Wire.zIndex n i ∈ S ∧ (∃ p, T i = some (x,p)) ∧ pinSlot X I i < z
  let B₀ := univ.filter fun i => Wire.zIndex n i ∈ S ∧ (∃ p, T i = some (x,p)) ∧ z ≤ pinSlot X I i
  obtain ⟨v',ha,ha'⟩ := exists_max_image A id ⟨v,mem_filter.mpr ⟨mem_univ _,hv,⟨_,hp⟩,hl⟩⟩
  obtain ⟨w',hb,hb'⟩ := exists_min_image B₀ id ⟨w,mem_filter.mpr ⟨mem_univ _,hw,⟨_,hq⟩,hr⟩⟩
  obtain ⟨_,hv',⟨p',hp'⟩,hl'⟩ := mem_filter.mp ha
  obtain ⟨_,hw',⟨q',hq'⟩,hr'⟩ := mem_filter.mp hb
  refine ⟨v',w',p',q',(pins_strict X I).lt_iff_lt.mp (hl'.trans_le hr'),?_,hp',hq',hv',hw',hl',hr'⟩
  intro u hu hu' b he
  have hs := a.convex _ _ _ hv' hw' hu hu'
  rcases lt_or_ge (pinSlot X I u) z with h|h
  · exact hu.not_ge (ha' u (mem_filter.mpr ⟨mem_univ _,hs,⟨_,he⟩,h⟩))
  exact hu'.not_ge (hb' u (mem_filter.mpr ⟨mem_univ _,hs,⟨_,he⟩,h⟩))

variable (a : Ribbon S D L) (g : Scan e δ F c S D T K L h)
  (hjoin : coherent F c D (projected e S T) L) (hj : Group.interior e δ F c j)
include a g hjoin hj

theorem Ribbon.at_col (hv : Wire.zIndex n v ∈ S) (hw : Wire.zIndex n w ∈ S)
    (hp : T v = some (e j,p)) (hq : T w = some (e j,q))
    (hl : pinSlot X I v < z) (hr : z ≤ pinSlot X I w) :
    (z,e j) ∈ Set.range (position Λ 𝒜) := by
  obtain ⟨v',w',p',q',ho,hg,hp',hq',hv',hw',hl',hr'⟩ := a.limits _ hv hw hp hq hl hr
  obtain ⟨x,hx⟩ := ((spanAt I (e j) ho).pos_iff z).mpr ⟨hl',hr'⟩
  rw [← hx]
  exact a.cover_gap g hj hjoin ho hg hp' hq' hv' hw' x

theorem Ribbon.both (hb : bracket I S T (e j) z) :
    (z,e j) ∈ Set.range (origin Λ 𝒜) ∧ (z,e j) ∈ Set.range (position Λ 𝒜) := by
  obtain ⟨v,w,p,q,hv,hw,hp,hq,hl,hr⟩ := hb
  have h₀ := a.at_col (t := t) (U := U) (μ := μ) (β := β) g hjoin hj hv hw hp hq hl hr.le
  refine ⟨?_,h₀⟩
  by_contra hn
  have ht : Tiled ℛ Λ 𝒜 := g.tiled
  have he {u} (hu : u ∈ Set.range (position Λ 𝒜)) : backbone ℛ (z,e j) u = 0 := by
    obtain ⟨i,rfl⟩ := hu
    exact ht.right (fun k hk => hn ⟨k,hk⟩) i
  let z' : FineTime n X I := ⟨z.val+1,lt_of_le_of_lt (Nat.succ_le_of_lt hr) (pinSlot X I w).isLt⟩
  have h₁ : z < z' := Nat.lt_succ_self _
  have h₂ : z' ≤ pinSlot X I w := hr
  by_cases hu : atPin ℛ z (e j) true
  · have hh := he h₀
    rw [backbone_full _ hu,spike,ite_eq_left rfl] at hh
    exact one_ne_zero hh
  have hh := he (a.at_col g hjoin hj hv hw hp hq (hl.trans h₁) h₂)
  have hz : z.val + 1 = z'.val := rfl
  simp only [backbone,Matrix.of_apply,hu,ite_false,free_between (z',e j) hz,
    spike,Prod.mk.injEq,h₁.ne,false_and,ite_true,zero_sub,sub_zero,ite_self] at hh
  norm_num at hh

end AH.Census.Group
