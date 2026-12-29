module

public import Pairing.PulseFromClosed
public import Pairing.WindingLit
public import Pairing.ScanMoves
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No forced entries are needed on a closed winding panel -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓘" => Included D₁ G
local notation "𝓩" => array T G V l₀ l₁

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}

variable (grid₀ : Spectral.Grid δ (side l))

namespace InteriorMove

open Filter

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem tiny_step (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hy : 1024 ≤ Y) (hg : 𝓖) : dt (side n)*(β*t) ≤ 1 := by
  have h₁ : 2 ≤ Y^100 := (by linarith : 2 ≤ Y).trans
    (le_self_pow₀ hg.wide (by decide))
  rw [dilate_spec ht hu,le_div_iff₀ ht] at h₁
  have h₂ : t ≤ U/2 := by linarith
  have h₃ : 2/Y ≤ 1 := (div_le_one (zero_lt_one.trans_le hg.wide)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₂ hβ.le).trans_eq (mul_div_assoc β U 2).symm)
    (by unfold dt; positivity)).trans ((le_mul_of_one_le_left hg.pos.le
      (by norm_cast; omega : 1 ≤ ((h+1:ℕ):ℝ))).trans (hg.cap.trans h₃))

theorem capped_block (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (ht' : dt (side n)*(β*t) ≤ 1) (hz : Piece.regular (Y^51) (z.tile Λ)) :
    (z.tile Λ).volume ≤ 1 := by
  cases z with
  | quiet => exact le_rfl
  | move s d =>
    let H := Matrix.submatrix Λ s.pos d.pos
    have hr : safeBack H := hz.2.2.1
    rcases hr with hc|⟨a,b,he⟩
    · exact hc
    have hh : H a b = Wick.Clock.overlap H := by
      have h := congrArg (fun A => A a b) he
      simpa only [needle,Matrix.of_apply, and_self,ite_true,eq_self] using h
    change Wick.Clock.overlap H ≤ 1
    rw [← hh]
    exact (le_abs_self _).trans ((entry_bound ht hβ hμ _ _).trans ht')

theorem turns (hc : ∀ _ : D₁.idx, False) :
    Beacon.signedMoves δ i₀ 𝓩 = ∑ z ∈ V, Beacon.stride δ i₀ z := by
  let _ : IsEmpty 𝓘 := ⟨fun j => hc j.val⟩
  rw [Beacon.signedMoves,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [array,live,Beacon.stride,sum_const_zero,zero_add,Fintype.sum_empty,add_zero]
  exact sum_coe_sort V (Beacon.stride δ i₀)

end InteriorMove

end Pulse
end AH.Census.Group
