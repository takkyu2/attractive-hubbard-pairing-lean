module

public import Pairing.MistHit
public import Pairing.TieFew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Taking the conditional lottery over an arbitrary outer law -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

theorem Thin.pull {Ω' : Type} {μ' : Mean Ω'} (h : Thin μ β X)
    (p : Ω' → Ω) (he : ∀ f, μ' (fun o => f (p o)) = μ f) :
    Thin μ' β (fun o => X (p o)) := by
  obtain ⟨E,k,hc,hj⟩ := h
  refine ⟨fun o => E (p o),k,⟨fun o => hc.bound (p o),fun o => hc.covers (p o)⟩,?_⟩
  intro Q hQ
  exact (he (event E Q)).le.trans (hj Q hQ)

open Tie (Dial)
variable {G : Ω → Dial (Bond n)} {u : Ω → Park.Field n}

def lotteryOf (μ : Mean Ω) (G : Ω → Dial (Bond n)) (u : Ω → Park.Field n) :
    Mean (Ω × Finset (Bond n)) :=
  μ.bind (fun o => ((G o).pool (u o)).map (Prod.mk o))

def minor (G : Ω → Dial (Bond n)) (u : Ω → Park.Field n) (z : Ω × Finset (Bond n)) :=
  z.2 \ (G z.1).tailSet (u z.1)

def margin (β : ℕ) := tax (twice β) 0 / 12

theorem margin_pos (β : ℕ) : 0 < margin β :=
  div_pos (tax_pos ..) (by norm_num)

theorem small_tail (μ : Mean Ω) (u : Ω → Park.Field n)
    (hd : ∀ o, (G o).δ ≤ margin β) :
    Sparse (lotteryOf μ G u) (3*margin β) (minor G u) := by
  intro F
  refine le_trans ?_ (μ.const _).le
  exact μ.mono fun o => (G o).pool_le (u o)
    (mul_le_mul_of_nonneg_left (hd o) (by norm_num)) F

theorem pool_thin (h : Thin μ (twice β) (fun o => Park.ends ((G o).tailSet (u o))))
    (hd : ∀ o, (G o).δ ≤ margin β) :
    Thin (lotteryOf μ G u) β (fun z => Park.ends z.2) := by
  have hp := margin_pos β
  have h₁ := h.pull (μ' := lotteryOf μ G u) Prod.fst (by
    intro f
    exact μ.congr fun o => ((G o).pool (u o)).const (f o))
  have h₂ := (small_tail μ u hd).thin (β := twice β) (by positivity)
    (by unfold margin; linarith)
  apply (h₁.union h₂).down
  intro z
  rw [← Park.ends_union]
  exact Park.ends_mono (fun e he => mem_union.mpr (or_iff_not_imp_left.mpr
    fun hn => mem_sdiff.mpr ⟨he,hn⟩))

end AH.Risk
