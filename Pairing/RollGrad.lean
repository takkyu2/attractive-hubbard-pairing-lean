module

public import Pairing.RollOne
import Mathlib.Tactic.Ring

/-! # A telescoping expansion by ordered pairs of names -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] {p : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
    {U : Finset I → ℝ} {S : Finset I}

def before (S : Finset I) (p : I → ℕ) (i : I) := S.filter fun j => p j < p i

def change (U : Finset I → ℝ) (i : I) (S : Finset I) := U (insert i S) - U S

omit [Fintype I] in
theorem by_rank (hp : Injective p) (U : Finset I → ℝ) (S : Finset I) :
    ∑ i ∈ S, change U i (before S p i) = U S - U ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hm⟩ := S.exists_max_image p hne
    have hb : before S p i = S.erase i := by
      ext j
      rw [before,mem_filter,mem_erase]
      exact ⟨fun h => ⟨ne_of_apply_ne p h.2.ne,h.1⟩,
        fun h => ⟨h.2,lt_of_le_of_ne (hm j h.2) (fun he => h.1 (hp he))⟩⟩
    have ha (j : I) (hj : j ∈ S.erase i) :
        before S p j = before (S.erase i) p j := by
      ext k
      simp only [before,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨ne_of_apply_ne p (h.2.trans_le (hm j (mem_erase.mp hj).2)).ne,h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    rw [← add_sum_erase _ _ hi,hb,
      sum_congr rfl (fun j hj => congrArg (change U j) (ha j hj)),
      ih _ (erase_ssubset hi),change,insert_erase hi]
    ring

def earlier (p : I → ℕ) (i : I) := before univ p i
def closer (p : I → ℕ) (d : I → I → ℕ) (i j : I) := before (earlier p i) (d i) j

def term (p : I → ℕ) (d : I → I → ℕ) (U : Finset I → ℝ) (e : I × I) :=
  (if e.2 = e.1 then change U e.1 ∅ else 0) +
    (if e.2 ∈ earlier p e.1 then change (change U e.1) e.2 (closer p d e.1 e.2) else 0)

theorem total (hp : Injective p) (hd : ∀ i, Injective (d i)) (U : Finset I → ℝ) :
    ∑ e, term p d U e = U univ - U ∅ := by
  rw [Fintype.sum_prod_type,← by_rank hp U univ]
  apply sum_congr rfl
  intro i _
  simp only [term,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,closer]
  rw [← sum_filter,show univ.filter (fun x => x ∈ earlier p i) = earlier p i by ext; simp,
    by_rank (hd i),earlier]
  ring

end AH.Roll
