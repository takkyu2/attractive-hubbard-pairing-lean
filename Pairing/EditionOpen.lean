module

public import Pairing.EditionClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recombination with a single cut in a specified direction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝒯" => Record X (side n)

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕆" => Edition.coin D₀
local notation "𝔽" => Edition.closed D₀
local notation "𝕐" => Edition.opened D₀

local notation "𝕠" => Edition.openWeight D₀


def keptOpen (z : Bool) (x : Ω) (T : 𝒯) :=
  ∃ j, 𝕆 j = x ∧ ∃ i r f, (D₀.scene j).accepted r (cut i z) f ∧ 𝕐 z j i r f = T

def singleOpen :=
  ∀ z j j' i r f i' r' f', (D₀.scene j).accepted r (cut i z) f →
    (D₀.scene j').accepted r' (cut i' z) f' → 𝕆 j = 𝕆 j' →
    𝕐 z j i r f = 𝕐 z j' i' r' f' → j = j'

theorem same_open (z : Bool) (j : J) (i i' : (D₀.scene j).L.I)
    (r r' : (D₀.scene j).L.Perm) (f f' : (D₀.scene j).L.Paths)
    (h : (D₀.scene j).accepted r (cut i z) f)
    (h' : (D₀.scene j).accepted r' (cut i' z) f')
    (he : 𝕐 z j i r f = 𝕐 z j i' r' f') : i = i' ∧ r = r' ∧ f = f' := by
  obtain ⟨hr,hi,hf⟩ := (D₀.checked j).recover r (cut i z) f r' (cut i' z) f'
    (.inr ⟨i,z,rfl⟩) (.inr ⟨i',z,rfl⟩) h.2 h'.2 he
  refine ⟨?_,hr,hf⟩
  by_contra hn
  have hh := congrFun hi i'
  simp [cut,hn] at hh

local notation "𝔽₁" => Edition.keptOpen D₀
local notation "𝕓" => Edition.singleOpen D₀

variable [Fintype J]

theorem open_sum (hs : 𝕓) (hc : D₀.central p τ) (z : Bool) :
    (𝕍).opened z = ∑ x, ∑ T, if 𝔽₁ z x T then 𝕠 p τ z x T else 0 := by
  have h := merge_records (α := fun j => (D₀.scene j).L.I ×
      (D₀.scene j).L.Perm × (D₀.scene j).L.Paths)
    𝕆 (fun j a => 𝕐 z j a.1 a.2.1 a.2.2)
    (fun j a => (D₀.scene j).accepted a.2.1 (cut a.1 z) a.2.2)
    (fun j a a' ha ha' he => by
      obtain ⟨hi,hr,hf⟩ := D₀.same_open z j _ _ _ _ _ _ ha ha' he
      exact Prod.ext hi (Prod.ext hr hf))
    (fun j j' a a' => hs z j j' a.1 a.2.1 a.2.2 a'.1 a'.2.1 a'.2.2) (𝕠 p τ z)
  refine (Stencil.sum_open (Z := 𝕎) (fun j => (D₀.checked j).distinct)
    (fun j => (D₀.checked j).known) D₀.prepared z).trans ?_
  simp only [Fintype.sum_prod_type,Prod.exists] at h
  refine (sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun f _ => D₀.cut_cost hc z j i r f).trans ?_
  refine h.trans (sum_congr rfl fun x _ => sum_congr rfl fun T _ => ?_)
  by_cases hp : 𝔽₁ z x T
  · rw [ite_eq_left hp]
    exact ite_eq_left hp
  rw [ite_eq_right hp]
  exact ite_eq_right hp

end Edition

end AH.Fibre.Lane
