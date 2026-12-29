module

public import Pairing.RetainEmbed
public import Pairing.TripGrade

/-! # Prepared scans in an exact common dimension, with the same marked sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}

variable {a : Arc X I} {u w : Bits J'}
include r

variable {A : Finset (Coord n)}

variable {l₁ l₂ l₃ l₄ : ℕ}

omit r
variable {W W' : Finset X} {M : ℕ} {ι : Fin M ↪ X}
local notation "ψ₁" => (Parcel.home W)
local notation "ψ₂" => (fun _ : ↥W => ())
local notation "ψ₅" => (Prepared ψ₁ δ ψ₂ () S D T K L h t U β η)
local notation "ψ₉" => (Fintype.card X)

variable [Fintype X]
theorem enlarge (hp : ψ₅) (hM : W.card ≤ M) (hX : M+K ≤ ψ₉) :
    ∃ ι : Fin M ↪ X, Nonempty (Retain ι ψ₁ (fun j => ι j ∈ W) ψ₂ True ()) ∧
      Prepared ι δ (fun j => ι j ∈ W) True S D T K L h t U β η := by
  obtain ⟨A,hA,he,hs⟩ := reserve hp.clean
  obtain ⟨ι,⟨r'⟩,he'⟩ := padded_sites hM ((Nat.add_le_add_left hA _).trans hX) he
  exact ⟨ι,⟨r'⟩,r'.lift_prepared hp hs he'⟩

open Heat.Motion Heat.Motion.Passage Function
variable {x₁ : X} {w₁ : Word B I}

omit [Fintype X] [AddCommGroup X] in
include r in
theorem lift_face (hx : face e' F' c' x₁) : face e F c x₁ := by
  obtain ⟨j,rfl,hj⟩ := hx
  exact ⟨_,r.same _,r.down _ hj⟩

omit [Fintype X] in
include r in
theorem lift_strand (hw : strand e' F' c' D δ x₁ w₁) : strand e F c D δ x₁ w₁ :=
  fun l => ⟨r.lift_face (hw l).1,r.lift_face (hw l).2⟩

omit [Fintype X] in
include r in
theorem lift_timing [Nonempty J] [Nonempty J'] (hw : strand e' F' c' D δ x₁ w₁)
    (z : Slots D w₁) :
    timing (scanDial e S T t β h) D δ x₁ w₁ z = timing (scanDial e' S T t β h) D δ x₁ w₁ z := by
  have hv {x : X} (hx : face e' F' c' x) : invFun e x = r.ix (invFun e' x) := by
    obtain ⟨j,rfl,_⟩ := hx
    rw [leftInverse_invFun e'.injective,← r.same,leftInverse_invFun e.injective]
  refine prod_congr rfl (fun l _ => ?_)
  simp only [scanDial,hv (hw l).1,hv (hw l).2,r.select_eq]

end Retain
end AH.Census.Group
