module

public import Pairing.LeapWords
public import Pairing.Trajectory

/-! # Coarse walk positions determine both sites of every firing -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I ι ρ B : Type} [AddCommGroup X] {δ : I → X}
  {D : B → Bin n} {x : ι → X}

variable {s : Scripts ι B I} {J : Type} {e : J ↪ X} {q : ρ → Leap B J} {θ : ρ → ι}
  [Fintype ι] [Fintype B] [Fintype ρ] {w : Tickets D q}
  {S : Finset (Coord n)} {L : ℕ}

structure Spelling (δ : I → X) (e : J ↪ X) (q : ρ → Leap B J)
    (θ : ρ → ι) (s : Scripts ι B I) (a : ρ ≃ MarkSlot s) : Prop where
  index : ∀ r, (a r).val = (θ r,(q r).bin)
  delta : ∀ r, direction δ (s (θ r) (q r).bin) = jumpVector e (q r)

variable {a : ρ ≃ MarkSlot s} (g : Spelling δ e q θ s a)
include g

omit [Fintype ι] [Fintype B] [Fintype ρ] in
theorem Spelling.injective : Function.Injective (fun r => (θ r,(q r).bin)) := by
  intro r t he
  exact a.injective (Subtype.ext ((g.index r).trans (he.trans (g.index t).symm)))

theorem Spelling.subtotal (i : ι) (G : B → Prop) [DecidablePred G] :
    (∑ r, if θ r = i ∧ G (q r).bin then jumpVector e (q r) else 0) =
      ∑ b, if G b then direction δ (s i b) else 0 := by
  let f (u : ι × B) := if u.1 = i ∧ G u.2 then direction δ (s u.1 u.2) else 0
  apply Eq.trans (b := ∑ u, f u)
  · refine Fintype.sum_of_injective _ g.injective _ _ ?_ ?_
    · rintro ⟨j,b⟩ hn
      have he : s j b = none := by
        by_contra h
        obtain ⟨r,hr⟩ := a.surjective ⟨(j,b),h⟩
        exact hn ⟨r,(g.index r).symm.trans (congrArg Subtype.val hr)⟩
      simp [f,he,direction]
    intro r
    simp only [f,g.delta]
  rw [Fintype.sum_prod_type]
  simp only [f,ite_and,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]

variable [Fintype X] [Fintype I]
local notation "χ₁" => moment X I D q w
local notation "γ₁" => curve e I D q w θ x

theorem Spelling.departure (d : Ribbon S D L) (r : ρ) :
    γ₁ (θ r) (χ₁ r) = beforeBin D δ (x (θ r)) (s (θ r)) (q r).bin := by
  rw [curve,beforeBin,← g.subtotal (θ r) (fun b => (D b).first < (D (q r).bin).first)]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases hh : θ t = θ r
  · by_cases he : (q t).bin = (q r).bin
    · obtain rfl := g.injective (Prod.ext hh he)
      simp
    have ho : χ₁ t < χ₁ r ↔ (D (q t).bin).first < (D (q r).bin).first :=
      (tick_strict _).lt_iff_lt.trans (d.moments (u := w t) (v := w r) he)
    simp [hh,ho]
  simp [hh]

theorem Spelling.destination (i : ι) {u : Stamp (side n) (Sweep.width X I)}
    (hu : ∀ r, θ r = i → χ₁ r < u) :
    γ₁ i u = afterAll δ (x i) (s i) := by
  have hh := g.subtotal i (fun _ => True)
  simp only [and_true,ite_true] at hh
  rw [curve,afterAll,← hh]
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases h : θ r = i
  · simp [h,hu r h]
  simp [h]

end AH.Census.Group
