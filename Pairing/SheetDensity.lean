module

public import Pairing.SheetHeat
import Mathlib.Tactic.Linarith

/-! # Summability on streams and evaluation of integer level masses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

def onField (M : Medium n) (u : Field n) := M.w (realFlow u)

theorem indicator_support (M : Medium n) (A₀ : Field n → Prop) :
    Function.support (fun w => M.w w * indicator A₀ w) ⊆ Set.range realFlow := by
  intro w hw
  by_contra hh
  have hn : ¬lifted A₀ w := fun ⟨u,hu,_⟩ => hh ⟨_,hu⟩
  change M.w w * indicator A₀ w ≠ 0 at hw
  exact hw (by rw [indicator,bit_false hn,mul_zero])

theorem indicator_density (hm : Weight (onField M)) (A₀ : Field n → Prop) :
    Density M.w (indicator A₀) := by
  refine ⟨fun w => bit_nn _,?_⟩
  have he := realFlow_inj.hasSum_iff (f := fun w => M.w w * indicator A₀ w)
    (a := ∑' u, onField M u * bit (A₀ u)) (fun w hw => not_ne_iff.mp fun hn =>
      hw (indicator_support M A₀ hn))
  refine (he.mp ((hm.mask A₀).sum.hasSum.congr_fun ?_)).summable
  intro u
  simp only [Function.comp_apply,indicator_at,onField]

def amount (M : Medium n) (H : Field n → Prop) :=
  ∑' u, onField M u * bit (H u)

theorem sheet_count (L : Gauge p) (ha : ∀ z, A₀ z → L.W (realFlow z) = 0)
    (k : ℤ) (M : Medium n) :
    QXY.Ray.count M.w L.W (indicator (sheet m h F R p A₀)) k =
      amount M (Leaf m h F R p A₀ k) := by
  let H := sheet m h F R p A₀
  have hs : Function.support (fun w => M.w w * slice L.W k (indicator H) w) ⊆ Set.range realFlow := by
    intro w hw
    apply indicator_support M H
    intro he
    apply hw
    change M.w w * slice L.W k (indicator H) w = 0
    rw [slice]
    split
    · exact he
    exact mul_zero _
  rw [QXY.Ray.count,massOf,← realFlow_inj.tsum_eq hs,amount]
  exact tsum_congr fun u => by rw [sheet_slice L ha]; rfl

end AH.Park
