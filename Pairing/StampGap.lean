module

public import Pairing.GapLocation

/-! # Consecutive marks on opposite sides of a division between bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}

variable (a : Ribbon S D L) (hf : ∀ b, frequent F c (D b) (projected e S T) L) (hj : F j = c)
    (hl : (D i).stop = u.val) (hr : (D k).first = u.val)

include a hf hj

theorem Ribbon.witness (b : B) : ∃ v, Wire.zIndex n v ∈ (D b).indices ∧ ∃ q, T v = some (e j,q) := by
  obtain ⟨u,p,_,_,hu⟩ := hf b j hj 0 (by simpa using a.long b)
  exact ⟨(D b).stage u,by rw [Bin.stage,Equiv.apply_symm_apply]; exact (D b).slot_mem hu.1,
    p,(projected_mark (a.fill.1.sub _) hu.1).mp hu⟩

include hl hr

theorem Ribbon.boundary_marks :
    ∃ l r p q, l < (D i).len ∧ r < (D k).len ∧
      T ((D i).stage l) = some (e j,p) ∧ T ((D k).stage r) = some (e j,q) ∧
      deserted T (e j) ((D i).stage l) ((D k).stage r) := by
  let M (b : B) := univ.filter fun v : Fin (side n) =>
    Wire.zIndex n v ∈ (D b).indices ∧ ∃ q, T v = some (e j,q)
  have hn (b) : (M b).Nonempty := by
    obtain ⟨v,hv⟩ := a.witness hf hj b
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image _ id (hn i)
  obtain ⟨w,hw,hm'⟩ := exists_min_image _ id (hn k)
  obtain ⟨_,he,p,hp⟩ := mem_filter.mp hv
  obtain ⟨_,he',q,hq⟩ := mem_filter.mp hw
  obtain ⟨l,h₁,h₂⟩ := mem_image.mp he
  obtain ⟨r,h₃,h₄⟩ := mem_image.mp he'
  have h₅ : (D i).stage l = v := (Wire.zIndex n).symm_apply_eq.mpr h₂
  have h₆ : (D k).stage r = w := (Wire.zIndex n).symm_apply_eq.mpr h₄
  have h₇ := a.where_in (i := i) (mem_range.mp h₁)
  have h₈ := a.where_in (i := k) (mem_range.mp h₃)
  rw [h₅] at h₇
  rw [h₆] at h₈
  refine ⟨l,r,p,q,mem_range.mp h₁,mem_range.mp h₃,?_⟩
  rw [h₅,h₆]
  refine ⟨hp,hq,?_⟩
  intro y hy hy' s hs
  rcases lt_or_ge y u with hh|hh
  · exact hy.not_ge (hm y (mem_filter.mpr
      ⟨mem_univ _,a.inside i (by omega) (by omega),s,hs⟩))
  exact hy'.not_ge (hm' y (mem_filter.mpr
    ⟨mem_univ _,a.inside k (by omega) (by omega),s,hs⟩))

end AH.Census.Group
