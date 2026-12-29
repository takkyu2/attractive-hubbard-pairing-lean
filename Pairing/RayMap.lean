module

public import Pairing.RayRail
public import Pairing.RayLink
import Mathlib.Tactic.Linarith

/-! # Lifted sheets and a uniform two-path estimate for arbitrary terminal cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

variable {A B : Cell n} {v : Bool → ℤ} {F : Cell n → Cell n}

open QXY.Dipole
namespace Frame

variable (h : Frame A B w v F) (o : Sample w)

def wire (h : Frame A B w v F) (o : Sample w) (e : Bond n) : Link n :=
  ⟨(plane F v o e.1, plane F v o (tip e)),by
    have hh := h.upper o e.1 (tip e)
    rw [dist_symm] at hh
    exact hh.trans (by have := dist_tip e; omega)⟩

def path (h : Frame A B w v F) (o : Sample w) : Route.Map n Link.src Link.dst A B where
  loc := plane F v o
  wire := h.wire o
  start _ := rfl
  finish _ := rfl
  r := pos v o 0
  s := pos v o w
  left := h.start_at o
  right := h.stop_at o
  p := (h.walk o le_rfl).choose
  flow := (h.walk o le_rfl).choose_spec.1
  holes := ∅

theorem tube : Tube w (center F v o) (projected (h.path o)) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact h.rail_near o ((h.walk o le_rfl).choose_spec.2 e (mem_filter.mp he).2)

theorem slope : Slope (h.path o) := by
  constructor
  · intro p q he
    change plane F v o p = plane F v o q at he
    exact congrArg Prod.fst (h.inj he)
  intro p q
  exact (h.upper o p q).trans (by omega)

theorem mission : Expedition (fair (Sample w)) h.path rate 2 :=
  ⟨h.slope,h.lower,h.film.price h.tube⟩

end Frame

theorem mission (A B : Cell n) :
    ∃ (Λ : Type) (π : Mean Λ) (T : Λ → Route.Map n Link.src Link.dst A B),
      Expedition π T rate 2 := by
  obtain ⟨w,v,F,h⟩ := frames A B
  exact ⟨Sample w,fair _,h.path,h.mission⟩

end AH.Cubic.RayPath
