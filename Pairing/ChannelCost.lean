module

public import Pairing.ChannelBasis
public import Pairing.PassiveMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Isometric localized variation, with entropy paid by a separate comparison system -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Tensor Kraus

variable {X I κ : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] (δ : I → X)
  {w : Arc X I → ℝ} {a : X → ℝ} {t U ν β : ℝ} {S : Finset X}
  {C : Columns (Fock X) κ} {R : SqR κ}
  (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Admissible w a)
  (h : Region t U ν β) (hδ : Simple δ) (hc : Passive S C) (hs : R.IsSymm)
local notation "T" => deformed δ t U w a
local notation "D" => effective δ w a
local notation "L" => left (Fock X) κ
local notation "E" => ev T β
include hd hw h hδ hc hs

theorem variation (s : Spectrum R) :
    β*scale t U*(E D - E (Cᵀ * L D * C)) ≤
      Real.log (total R 1) + E (Cᵀ * right (Fock X) κ R * C) +
        β*scale t U*(s.fee S.card * (t/U)) := by
  let V := right (Fock X) κ s.frameᵀ * C
  have hv : Passive S V := hc.rotate s.iso
  have ht := deformed_symm δ t U w a hw.rev_eq
  have hh := sum_le_sum (s := univ) fun k _ => local_transition δ hd hw h
    (hv.cap k) (by positivity) hδ (hv.away k) (hv.preserves k) (s.charge k)
  have hf := s.premium_sum S.card (t/U)
  unfold Spectrum.premium at hf
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    channel_charge s hc.iso ht β,channel_cost s hc.iso β D,hf] at hh
  have he := channel_return s hc.iso ht β hs
  unfold V at hh
  linarith only [hh,he]

end AH.Effective
