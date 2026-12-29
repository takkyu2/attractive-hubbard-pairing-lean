module

public import Pairing.OrderedBin

/-! # A gap that crosses a cut joins two equal pin values -/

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

def deserted (T : Record X (side n)) (x : X) (v w : Fin (side n)) :=
  ∀ u : Fin (side n), v < u → u < w → ∀ p, T u ≠ some (x,p)

namespace Ribbon

variable (a : Ribbon S D L) (hf : ∀ b, frequent F c (D b) (projected e S T) L) (hj : F j = c)
  (hne : i ≠ k) (hl : l < (D i).len) (hr : r < (D k).len)
  (ho : (D i).stage l < (D k).stage r)
  (hg : deserted T (e j) ((D i).stage l) ((D k).stage r))
include a hf hj hne hl hr ho hg

theorem consecutive : (D i).stop = (D k).first := by
  have h₀ := a.separate hne hl hr ho
  have h₁ := a.where_in hl
  have h₂ := a.where_in hr
  have ht := a.pos
  by_contra he
  let x : Fin (side n) := ⟨(D i).stop,by omega⟩
  have hx : x.val = (D i).stop := rfl
  have ha : (D i).stage l < x := h₁.2
  have hb : x < (D k).stage r := by omega
  obtain ⟨b,s,hs,hx'⟩ := a.member (a.convex _ _ _ (a.sub hl) (a.sub hr) ha hb)
  have hi : i ≠ b := by
    rintro rfl
    have := a.where_in hs
    omega
  have hk : b ≠ k := by
    rintro rfl
    have := a.where_in hs
    omega
  have h₃ := a.separate hi hl hs (by rw [hx']; exact ha)
  have h₄ := a.separate hk hs hr (by rw [hx']; exact hb)
  obtain ⟨u,p,_,_,hu⟩ := hf b j hj 0 (by simpa using a.long b)
  have h₅ := a.where_in hu.1
  exact hg _ (by omega) (by omega) p ((projected_mark (a.fill.1.sub b) hu.1).mp hu)

theorem margins : (D i).len ≤ l+2*L ∧ r < 2*L := by
  have h₀ := a.separate hne hl hr ho
  have h₁ := a.where_in hl
  have h₂ := a.where_in hr
  constructor
  · by_contra! he
    obtain ⟨u,p,h₃,_,hu⟩ := hf i j hj (l+1) (by omega)
    have h₄ := a.where_in hu.1
    exact hg _ (((a.straight i).lt hl hu.1).mpr h₃)
      (by omega) p ((projected_mark (a.fill.1.sub i) hu.1).mp hu)
  by_contra! he
  obtain ⟨u,p,_,h₃,hu⟩ := hf k j hj 0 (by simpa using a.long k)
  have h₄ := a.where_in hu.1
  exact hg _ (by omega) (((a.straight k).lt hu.1 hr).mpr (by omega))
    p ((projected_mark (a.fill.1.sub k) hu.1).mp hu)

theorem seam_span (hw : coherent F c D Φ L)
    (ha : T ((D i).stage l) = some (e j,p))
    (hb : T ((D k).stage r) = some (e j,q)) :
    p = q ∧ ((D k).stage r).val ≤ ((D i).stage l).val + 4*L := by
  have h₀ := a.consecutive hf hj hne hl hr ho hg
  obtain ⟨h₁,h₂⟩ := a.margins hf hj hne hl hr ho hg
  refine ⟨hw.same (Bin.next (a.straight i) (by omega) h₀) hj
    ((projected_mark (a.fill.1.sub i) hl).mpr ha) ((projected_mark (a.fill.1.sub k) hr).mpr hb)
    h₁ h₂,?_⟩
  rw [a.straight _ _ hl,a.straight _ _ hr]
  unfold Bin.stop Bin.first at h₀
  omega

end Ribbon
end AH.Census.Group
