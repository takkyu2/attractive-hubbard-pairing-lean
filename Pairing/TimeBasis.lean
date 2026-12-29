module

public import Pairing.WalkMean
public import Pairing.PileAccount
public import Pairing.TimeCharge
public import Pairing.TimeToll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common bounds and spatial support of a survey -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}

variable {A : Finset B} {R₀ : ℝ} {V : Finset X} {o : Program ι I D}
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')

omit [Nonempty J] [Fintype ι] [Fintype B] [Fintype J] in
theorem section_part_time {q : ℝ} (hT : (occupiedSteps T).card ≤ L) (hτ : 0 ≤ τ₀)
    (hm : q ≤ ((a₂.val:ℝ)-a₁.val-L)*b₀ + R) :
    q ≤ ((age I T (w₁,0):ℝ) - age I T (u₁,0))*b₀ + R := by
  have he : a₂.val ≤ age I T (w₁,0) + L := (age_stamp I T a₂ 0).2.trans
    (Nat.add_le_add_left hT _)
  have he' : (a₂.val:ℝ) ≤ age I T (w₁,0) + (L:ℝ) := by exact_mod_cast he
  have hh : (age I T (u₁,0):ℝ) ≤ a₁.val := by exact_mod_cast (age_stamp I T a₁ 0).1
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by linarith only [he',hh]) (by unfold dt; positivity)) _)

include z in
omit [Nonempty J] [Fintype ι] in
theorem Survey.bounds : Collection.Bounds δ t U μ β ν H b' S L h a m' k' Z₁ := by
  refine ⟨z.he₁,z.hk,z.hi,z.hd,z.ht,z.hβ,z.hU,z.hn,z.hv,z.hμ,z.hy,z.hbb,z.hyb,z.hw₀,z.he₀,
    z.hd₀,z.hg,z.hS,z.hpos,?_⟩
  have := z.ht
  have := z.hU
  have hd₁ : 1 ≤ (d₀:ℝ) := by exact_mod_cast z.hI
  have h₁ : ν-4*d₀ ≤ 0 := by linarith only [hd₁,z.hv]
  rw [z.hμ,chem,neg_div,neg_add_eq_sub,sub_add_cancel]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h₁ (by unfold scale; positivity)) (by norm_num)

omit [Nonempty J] [Fintype ι] [Fintype B] [Fintype J] in
theorem display_inside (he : ∀ j, F j = c → e j ∈ V) (j : Deck e I F c S D T L) :
    (𝒜 j).lower.site ∈ V ∧ (𝒜 j).upper.site ∈ V := by
  obtain ⟨P,hP⟩ := j
  change P.lower.site ∈ V ∧ P.upper.site ∈ V
  cases P with
  | quiet s p =>
    obtain ⟨k,hk,hk'⟩ := hP.2.1
    have ha : s.site ∈ V := hk' ▸ he k hk
    exact ⟨ha,ha⟩
  | move s d =>
    obtain ⟨b,⟨k,l,r,hb,hk,hF,rfl⟩,⟨j,l',r',hb',hj,hF',rfl⟩⟩ := hP
    exact ⟨he j hF',he k hF⟩

end AH.Census.Group
