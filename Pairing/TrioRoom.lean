module

public import Pairing.TrioGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common time guards for every pair of active bins inside the observed interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices
local notation "N₇" => side n

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

variable {a m N M K A h k' : ℕ} {b' H η ν β μ t' U D₀ R : ℝ}
    {i₀ j₀ : Fin p} {δ : I → X}
local notation "𝖽₈" => F.offset
local notation "𝗓₈" => (F.offset+p*F.period-1)

def sheltered (i j : Fin p) (L a k N : ℕ) :=
  ∃ u v, guardsTime 𝓓₇ L a u v ∧ u.val+k ≤ (F.cut i false).val ∧
    (F.cut j true).val+2*N+k ≤ v.val

theorem inner (hs : F.sheltered i₀ j₀ L a k N) (hi : i₀ ≤ i) (hj : j ≤ j₀) :
    F.sheltered i j L a k N := by
  obtain ⟨u,v,hu,hv,hg⟩ := hs
  exact ⟨u,v,hu,hv.trans (F.lower hi false),le_trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Fin.le_def.mp (F.lower hj true)) _) _) hg⟩

theorem margin (hl : F.offset+2*F.edge+Panel.reserve L a+k ≤ (ξ₇).val)
    (hr : (ζ₇).val+2*N+k+Panel.reserve L a+2*F.edge ≤ F.offset+p*F.period) :
    F.sheltered i j L a k N := by
  let x : Fin p := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  let y : Fin p := ⟨p-1,by have := i.isLt; omega⟩
  have hx : (F.bins (x,some false)).stop = F.offset+2*F.edge := by
    rw [F.last]; simp [base,shift,extent,beginAt,x]
  have hy : (F.bins (y,some true)).first+2*F.edge = F.offset+p*F.period := by
    rw [F.first]
    have he : y.val+1 = p := Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt)
    calc
      _ = F.offset+(y.val+1)*F.period := by
        simp only [base,shift,beginAt,period]
        ring
      _ = _ := by rw [he]
  have he : F.offset+p*F.period ≤ N₇ := F.stop
  have hp := F.pos
  refine ⟨⟨F.offset+2*F.edge+Panel.reserve L a,by omega⟩,
    ⟨(ζ₇).val+2*N+k,by omega⟩,⟨(x,some false),(y,some true),Nat.add_le_add_right hx.le _,?_⟩,hl,le_rfl⟩
  change (ζ₇).val+2*N+k+Panel.reserve L a ≤ _
  omega

theorem in_range (hu : Wire.zIndex n u ∈ 𝓢₇) :
    𝖽₈ ≤ u.val ∧ u.val ≤ 𝗓₈ := by
  have := (F.mem_full u).mp hu
  omega

theorem range_live (i : Fin p) : 𝖽₈ ≤ 𝗓₈ ∧ 𝗓₈ < N₇ := by
  have h := F.stop
  have hp : 0 < p*F.period :=
    Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) (by unfold period; have := F.pos; omega)
  change F.offset+p*F.period ≤ N₇ at h
  omega

end AH.Census.Group.Trio
