module

public import Pairing.DetourLit
import Mathlib.Tactic.Linarith

/-! # Flattening a route separately along all blocked components -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Detour
open QXY QXY.Ray QXY.Dipole Park

variable {n : ℕ} {a b x y z : Site n} {e : Bond n} {p : Stream n}
  {A B U V P Q : Finset (Site n)} {R S T W : Finset (Bond n)}

def sent (p : Stream n) (a b : Site n) :=
  ∀ x, source x p = unitAt a x - unitAt b x

def far (U : Finset (Site n)) (a : Site n) :=
  ∀ P, Island U P → ∀ x ∈ P, 4*P.card < dist x a

def root (P : Finset (Site n)) : Site n :=
  if h : P.Nonempty then h.choose else 0

theorem root_mem (hp : linked P) : root P ∈ P := by
  rw [root,dite_eq_left hp.1]
  exact hp.1.choose_spec

def localSheet (p : Stream n) (P : Finset (Site n)) := chart p (root P) (P.card+1)

theorem cancel (hp : sent p a b) (ha : far U a) (hb : far U b)
    (hi : Island U P) (he : tail e ∈ P) : rot n (localSheet p P) e = p e := by
  have hx := root_mem hi.chain
  have h₁ := ha P hi _ hx
  have h₂ := hb P hi _ hx
  have h₃ := side_bound (root P) a
  have h₄ := card_pos.mpr hi.chain.1
  apply chart_rot _ (by omega)
  · have ht := dist_tri (root P) (tail e) e.1
    rw [dist_symm (tail e) e.1] at ht
    have := hi.chain.diameter hx he
    have := (QXY.Dipole.ends e).1
    omega
  intro y hy
  rw [hp,unitAt,unitAt,bit_false (show y ≠ a from by rintro rfl; omega),
    bit_false (show y ≠ b from by rintro rfl; omega),sub_zero]

def sheet (p : Stream n) (S : Finset (Bond n)) (x : Site n) :=
  if x ∈ zone p S then localSheet p (component (Park.ends S) x) x else 0

def bypass (p : Stream n) (S : Finset (Bond n)) := p - rot n (sheet p S)

theorem sent.bypass (hp : sent p a b) (S : Finset (Bond n)) :
    sent (Detour.bypass p S) a b :=
  fun x => by rw [Detour.bypass,map_sub,rot_source,sub_zero,hp]

theorem outside (h : e ∉ watch p S) : bypass p S e = 0 := by
  obtain ⟨he,hz⟩ := not_or.mp (mt mem_union.mpr h)
  obtain ⟨hx,hy⟩ := not_or.mp (mt incident_iff.mpr hz)
  have hp := not_not.mp (mt on_track.mpr he)
  rw [bypass,Pi.sub_apply,rot_at,sheet,sheet,ite_eq_right hx,ite_eq_right hy,hp,sub_zero,sub_zero]

theorem barrier (hp : sent p a b) (ha : far (Park.ends S) a)
    (hb : far (Park.ends S) b) (he : e ∈ S) : bypass p S e = 0 := by
  have ht := ends_tail he
  have hh := ends_head he
  have hz : tail e ∈ zone p S ↔ head e ∈ zone p S :=
    lit_stable _ _ _ ht _ hh (Park.unit e)
  by_cases h : tail e ∈ zone p S
  · let P := component (Park.ends S) (tail e)
    have hi : Island (Park.ends S) P := island ht
    have h₁ : tail e ∈ P := self_mem ht
    have h₂ : head e ∈ P := (hi.closed _ ht _ hh (Park.unit e)).mp h₁
    have hm := cancel hp ha hb hi h₁
    rw [rot_at] at hm
    rw [bypass,Pi.sub_apply,rot_at,sheet,sheet,ite_eq_left h,ite_eq_left (hz.mp h),
      hi.identify h₂,hm,sub_self]
  apply outside
  intro hw
  rcases mem_union.mp hw with he'|he'
  · exact h (belongs.mpr ⟨_,singleton_link _,singleton_subset_iff.mpr ht,
      mem_singleton_self _,_,mem_singleton_self _,ends_tail he'⟩)
  exact h ((incident_iff.mp he').elim id hz.mpr)

theorem confined (hp : sent p a b) (ha : far (Park.ends S) a)
    (hb : far (Park.ends S) b) (he : bypass p S e ≠ 0) : e ∈ usable p S :=
  mem_sdiff.mpr ⟨of_not_not (fun h => he (outside h)),fun h => he (barrier hp ha hb h)⟩

end AH.Detour
