module

public import Pairing.PathRich
public import QXY.OpenChannels
public import Pairing.ParkSource
import Mathlib.Tactic.Linarith

/-! # A local primitive rules out pinned obstructions away from the endpoints -/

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

theorem local_zero (hc : (network n).Circuit W) (p : Field n) (f : Surface n)
    (hf : ∀ e ∈ foot W, rot n f e = realFlow p e) : flux W p = 0 := by
  suffices (flux W p:ℝ) = 0 by exact_mod_cast this
  rw [flux,Int.cast_sum,← hc.real f]
  refine sum_congr rfl (fun a ha => ?_)
  have he := hf a.1 (mem_image.mpr ⟨_,ha,rfl⟩)
  rw [rot_at,realFlow] at he
  simp only [signed,network]
  split
  · rw [Int.cast_neg,← he,neg_sub]
  exact he.symm

theorem avoid (p : Field n) (T : Trial (realFlow p) bgt)
    (hp : ∀ e, (p e).natAbs ≤ 2)
    (h₁ : 0 ∉ cloud 6 (ends R)) (h₂ : T.point ∉ cloud 6 (ends R)) :
    ∃ f : Height n, (∀ e ∈ R, (p+grad n f) e = 0) ∧
      ∀ e, ((p+grad n f) e).natAbs ≤ 10 := by
  rcases bounded_or_obstruction 10 R p with ⟨f,hf,he⟩|⟨W,ho⟩
  · refine ⟨f,hf,fun e => ?_⟩
    by_cases hh : e ∈ R
    · rw [hf _ hh]; simp
    exact he _ hh
  have hd := ho.dense hp
  obtain ⟨x,hx⟩ := hd.1.1
  let r := (points W).card
  have h₀ := hd.far hx h₁
  have hh := hd.far hx h₂
  have hr : r+r < QXY.side n := by
    have := side_bound x 0
    unfold r
    omega
  have hs : Solenoidal (realFlow p) x r := by
    intro y hy
    apply T.support
    · rintro rfl; unfold r at hy; omega
    rintro rfl; unfold r at hy; omega
  have hz := local_zero ho.loop p (chart (realFlow p) x r) fun e he =>
    chart_rot hs hr (hd.1.diameter hx (start_in he))
  have := ho.excess
  omega

end AH.Park
