module

public import Pairing.TrioPairs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact exchange time in complete periods spanning two cuts -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

def between (i j : Fin p) :=
  (univ.filter fun z : Fin p => i ≤ z ∧ z ≤ j) ×ˢ (univ : Finset (Option Bool))

theorem covers (i j : Fin p) : coversTime 𝓓₇ (between i j) (F.cut i false) (F.cut j true) := by
  intro x u hu hv h
  have hl := (F.mem _ _).mp h
  rw [Fin.le_def,F.start] at hu
  rw [Fin.le_def] at hv
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,mem_univ _⟩
  · by_contra! he
    have hz := hl.2.trans_le ((F.contained _).2.trans (F.earlier he))
    omega
  · by_contra! he
    have hz := (F.earlier he).trans ((F.contained x).1.trans hl.1)
    have hf := F.finish j
    have := F.pos
    omega

theorem amount (i j : Fin p) (τ : ℝ) :
    partTime 𝓓₇ (between i j) τ = ((j.val+1-i.val:ℕ):ℝ)*F.period*(dt (side n)*τ) := by
  let W := univ.filter fun z : Fin p => i ≤ z ∧ z ≤ j
  have he : W.card = j.val+1-i.val := by
    have hm : W.image Fin.val = Icc i.val j.val := by
      ext u
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact mem_Icc.mpr (mem_filter.mp hv).2
      intro hu
      obtain ⟨hl,hr⟩ := mem_Icc.mp hu
      exact mem_image.mpr ⟨⟨u,hr.trans_lt j.isLt⟩,mem_filter.mpr ⟨mem_univ _,hl,hr⟩,rfl⟩
    rw [← card_image_of_injective W Fin.val_injective,hm,Nat.card_Icc]
  unfold partTime between
  rw [sum_product]
  simp only [F.bin_time,Fintype.sum_option,extent,sum_const,nsmul_eq_mul]
  rw [card_univ,Fintype.card_bool]
  rw [he,period]
  push_cast
  ring

theorem extra (h : i ≤ j) :
    (j.val+1-i.val)*F.period + (ξ₇).val = (ζ₇).val + 2*F.edge := by
  have hf := F.finish j
  rw [F.start,Nat.sub_mul,Nat.add_mul,one_mul]
  unfold beginAt at *
  have he := Nat.mul_le_mul_right F.period (Fin.le_def.mp h)
  omega

end AH.Census.Group.Trio
