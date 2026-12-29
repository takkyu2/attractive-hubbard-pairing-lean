module

public import Pairing.ParkBill
public import Pairing.ParkAllow
public import Pairing.ParkSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Verifying both smallness conditions for the nearest-site repair rule -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

variable {γ q : ℝ}

def touches (x : Site n) := univ.filter fun i : Piece n => x ∈ zone i
def surround (P : Finset (Site n)) := P.biUnion fun x => disk x 1

theorem surround_card (P : Finset (Site n)) : (surround P).card ≤ 9*P.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun x _ => disk_card x 1)).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]
  norm_num

theorem supported (h : 1296 * Real.exp (-γ) ≤ q) (hq : q ≤ 1/2)
    (hp : ∀ i ∈ J, ∃ x ∈ P, x ∈ zone i) :
    ∑ i ∈ J, Kit.penalty size γ i ≤ P.card*(2*q) := by
  have ht (x : Site n) : ∑ i ∈ touches x, Kit.penalty size γ i ≤ 2*q :=
    single_site (x := x) h hq fun i hi => (mem_filter.mp hi).2
  refine (covered (Kit.penalty size γ) (fun _ => (Real.exp_pos _).le) J P touches
    (fun i hi => ?_)).trans ((sum_le_sum fun x _ => ht x).trans_eq ?_)
  · obtain ⟨x,hx,hh⟩ := hp i hi
    exact ⟨x,hx,mem_filter.mpr ⟨mem_univ i,hh⟩⟩
  rw [sum_const,nsmul_eq_mul]

def enough (G : Dial (Bond n)) (γ : ℝ) :=
  0 ≤ γ ∧ 1296 * Real.exp (-γ) ≤ 1/16 ∧
    4*(max G.unitCost 0 + 2)+γ+1 ≤ G.ζ/4*((G.h:ℝ)^2/4)

theorem ensure (h : enough G γ) : (model G).Control G size 4 γ := by
  refine ⟨size_pos,by norm_num,h.1,fun i => ?_,fun i p hp => ?_,h.2.2,?_,?_⟩
  · change ((taken i).card:ℝ) ≤ 4 * size i
    exact_mod_cast taken_card i
  · change accepts G i p at hp
    refine le_trans ?_ hp.mass
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact div_le_self (sq_nonneg _) (by norm_num)
  · intro U i
    refine le_trans (supported (P := surround (zone i)) h.2.1 (by norm_num)
      (fun j hj => ?_)) ?_
    · have hn : ¬ aside (zone i) (zone j) := (mem_filter.mp hj).2
      unfold aside at hn
      push Not at hn
      obtain ⟨x,hx,y,hy,hd⟩ := hn
      exact ⟨y,mem_biUnion.mpr ⟨x,hx,mem_disk.mpr hd⟩,hy⟩
    have hs : ((surround (zone i)).card:ℝ) ≤ 9*size i := by
      exact_mod_cast surround_card (zone i)
    linarith [Nat.cast_nonneg (α := ℝ) (size i)]
  intro U e
  refine le_trans (supported (P := {tail e,head e}) h.2.1 (by norm_num)
    (fun i hi => ?_)) ?_
  · have select {p : Piece n → Prop} {d : DecidablePred p} {i : Piece n}
        (h' : i ∈ @Finset.filter _ p d U) : p i := (mem_filter.mp h').2
    rcases incident_iff.mp (show e ∈ incident (zone i) from select hi) with h₁|h₁
    · exact ⟨tail e,by simp,h₁⟩
    exact ⟨head e,by simp,h₁⟩
  have hs : (({tail e,head e} : Finset (Site n)).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le ..).trans (by simp : ({head e} : Finset (Site n)).card+1 ≤ 2)
  linarith

end AH.Park
