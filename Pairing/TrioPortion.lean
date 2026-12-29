module

public import Pairing.TrioPeriods
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A contiguous family inherits the original static and active bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓢₇" => F.full.indices

variable {a b c d r s : ℕ} {τ : ℝ}

def portion (h : s+r ≤ p) : Trio n r where
  offset := F.offset + s*F.period
  edge := F.edge
  core := F.core
  pos := F.pos
  size := F.size
  stop := by
    have h₁ := Nat.mul_le_mul_right F.period h
    rw [Nat.add_mul] at h₁
    exact (Nat.add_assoc ..).le.trans ((Nat.add_le_add_left h₁ _).trans F.stop)

variable {f : Slot r → Slot p}

theorem portion_bins (h : s+r ≤ p) (hf : RangeAt f s) :
    F.bins ∘ f = (F.portion h).bins := by
  funext j
  have he : F.base (f j) = (F.portion h).base j := by
    rw [base,base,beginAt,beginAt,(hf j).1,(hf j).2,Nat.add_mul,← Nat.add_assoc]
    rcases j with ⟨i,t⟩
    rcases t with _|⟨_|_⟩ <;> rfl
  have hl : F.extent (f j).2 = (F.portion h).extent j.2 := by
    rw [(hf j).2]
    rcases j with ⟨i,t⟩
    rcases t with _|⟨_|_⟩ <;> rfl
  simp only [Function.comp_apply,bins]
  congr 1

theorem portion_in (h : s+r ≤ p) : (F.portion h).full.indices ⊆ 𝓢₇ := by
  intro t ht
  obtain ⟨v,hv⟩ := (Wire.zIndex n).surjective t
  subst t
  rw [F.mem_full]
  rw [(F.portion h).mem_full] at ht
  change F.offset+s*F.period ≤ v.val ∧ v.val < F.offset+s*F.period+r*F.period at ht
  have h₁ := Nat.mul_le_mul_right F.period h
  rw [Nat.add_mul] at h₁
  omega

end AH.Census.Group.Trio
