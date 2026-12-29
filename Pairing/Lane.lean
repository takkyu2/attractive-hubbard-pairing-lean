module

public import Pairing.PanelTrack
public import Pairing.PulseBack
public import Pairing.DriftSum
import Mathlib.Tactic.Positivity

/-! # Each quiet channel contains all live stages of its physical gate -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

def lane (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (s d : σ) :=
  let W := lines δ t U μ β T
  Wick.Clock.channel (ArrayCore.calm W A) (fun i => (x W A i).1) (fun i => (y W A i).1) s d

local notation "𝕃" => lane δ t U μ β T A
variable {s d : σ} {p q : Bool} {a b : Strip X I N}
  {l : Index X I} {u : Fin N}
  (h : Tiled (finePins I T) (lines δ t U μ β T) A)
  (ha : A s = .quiet a p) (hb : A d = .quiet b q)

omit [LinearOrder σ] in
theorem quiet_charges (ha : A s = .quiet a p) : (P s).charged = false := by
  rw [pieces,ha]; rfl

include h ha hb

theorem lane_info {i : E} (hi : i ∈ 𝕃 s d) :
    stage i ∈ track T a ∩ track T b ∧ a.site = tail δ (gate i) ∧ b.site = head δ (gate i) := by
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hi
  change (ys i).1 = s at hs
  change (xs i).1 = d at hd
  have hh := hits h i
  rw [hs,hd,ha,hb,quiet_foot,quiet_foot] at hh
  obtain ⟨v,hv,he⟩ := mem_image.mp hh.1
  obtain ⟨w,hw,hf⟩ := mem_image.mp hh.2
  obtain ⟨rfl,hy⟩ := Prod.mk.inj he
  obtain ⟨rfl,hx⟩ := Prod.mk.inj hf
  exact ⟨mem_inter.mpr ⟨hv,hw⟩,hy,hx⟩

theorem lane_has (hy : a.site = tail δ l) (hx : b.site = head δ l)
    (hu : u ∈ track T a ∩ track T b) (hn : dt N * rate t (μ+U/2) β l ≠ 0) :
    ∃ i ∈ 𝕃 s d, i.val = gateSlot u l := by
  have hv := h.valid s
  have hv' := h.valid d
  rw [ha] at hv
  rw [hb] at hv'
  obtain ⟨ha',hb'⟩ := mem_inter.mp hu
  obtain ⟨ht,h₁,h₂⟩ := (active (show a.BoundedBy ℛ p p from hv) l).mp ha'
  obtain ⟨_,h₃,h₄⟩ := (active (show b.BoundedBy ℛ q q from hv') l).mp hb'
  have he : Λ (gateSlot u l,tail δ l) (gateSlot u l,head δ l) ≠ 0 := by
    rw [service_line _ _ _ _ _ _ ((serviced I T).mpr ⟨u,ht,rfl⟩)]
    simpa [spike] using hn
  obtain ⟨i,hi,hs,hd,hi'⟩ := h.recover (timed δ t U μ β T)
    (quiet_charges ha) (quiet_charges hb)
    (by rw [ha]; exact ⟨hy,h₁,h₂⟩)
    (by rw [hb]; exact ⟨hx,h₃,h₄⟩) he
  exact ⟨i,mem_filter.mpr ⟨hi,hs,hd⟩,hi'⟩

end AH.Sweep.Panel
