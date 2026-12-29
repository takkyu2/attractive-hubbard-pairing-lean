module

public import Pairing.CubeFee
import Mathlib.Tactic.Linarith

/-! # Lifting the dual obstacle components and the questions of a route -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

def projected (M : Map n u v a b) := (Detour.track M.p).image (fun e => M.loc e.1)

structure Slope (M : Map n u v a b) : Prop where
  inj : Injective M.loc
  lip : ∀ x y, gap (M.loc x) (M.loc y) ≤ 16*dist x y

structure Contains (M : Map n u v a b) (W : Finset E) (U : Finset (Cell n)) : Prop where
  lift : ∀ x ∈ Park.ends (M.blocked W), M.loc x ∈ U
  rim : ∀ e ∈ Park.incident (Park.ends (M.blocked W)), M.loc e.1 ∈ U
  first : M.r ∈ M.holes → a ∈ U
  last : M.s ∈ M.holes → b ∈ U

omit [Fintype E] in
theorem Slope.near (h : Slope M) {x y : Site n} (hd : dist x y ≤ 1) :
    gap (M.loc x) (M.loc y) ≤ 16 :=
  (h.lip x y).trans (by omega)

omit [Fintype E] in
theorem Slope.link (h : Slope M) {T : Finset (Site n)} (ht : Park.linked T) :
    linked (T.image M.loc) := by
  refine ⟨ht.1.image _,?_⟩
  intro V hv x hx y hy
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
  let P := univ.filter fun z => M.loc z ∈ V
  have hp (z) : z ∈ P ↔ M.loc z ∈ V := by simp [P]
  rw [← hp,← hp]
  refine ht.2 P ?_ _ hxx _ hyy
  intro a' ha b' hb hab
  rw [hp,hp]
  exact hv _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) (h.near hab)

omit [Fintype E] in
theorem reaches_image {T : Finset (Site n)} (ht : Park.linked T)
    (hi : ∀ z ∈ T, z ∈ Park.ends (M.blocked W)) (h : Slope M)
    (hu : Contains M W U) {V : Finset (Cell n)} (hs : stable U V) :
    ∀ x ∈ T, ∀ y ∈ T, M.loc x ∈ V ↔ M.loc y ∈ V := by
  intro x hx y hy
  have he : T.image M.loc ⊆ U := image_subset_iff.mpr fun z hz => hu.lift z (hi z hz)
  exact (h.link ht).2 V (hs.down he) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

def contacts (U B : Finset (Cell n)) (x : Cell n) :=
  x ∈ B ∨ (x ∈ U ∧ meets (component U x) B)

omit [Fintype E] in
theorem on_road (h : Slope M) (hu : Contains M W U)
    (he : j ∈ M.ask W) : contacts U (projected M) (u j) := by
  obtain ⟨e,hw,rfl⟩ := M.mem_edges.mp he
  rw [M.start]
  rcases mem_union.mp hw with he|he
  · exact .inl (mem_image.mpr ⟨_,he,rfl⟩)
  have hr := hu.rim e (Park.incident_mono (Detour.lit_in _ _) he)
  refine .inr ⟨hr,?_⟩
  obtain ⟨x,hx,h₁⟩ : ∃ x ∈ Detour.zone M.p (M.blocked W), dist e.1 x ≤ 1 := by
    rcases Park.incident_iff.mp he with hh|hh
    · exact ⟨_,hh,(QXY.Dipole.ends e).1⟩
    exact ⟨_,hh,(QXY.Dipole.ends e).2⟩
  obtain ⟨T,ht,hi,hx,y,hy,hy'⟩ := Detour.belongs.mp hx
  have hs := component_stable U (M.loc e.1)
  have h₂ := (hs _ hr _ (hu.lift x (hi hx)) (h.near h₁)).mp (self_mem hr)
  have h₃ := (reaches_image ht (fun _ hz => hi hz) h hu hs _ hx _ hy).mp h₂
  obtain ⟨f,hf,hf'⟩ := Park.ends_mem.mp hy'
  have hh : dist f.1 y ≤ 1 := by
    rcases hf' with rfl|rfl
    · exact (QXY.Dipole.ends f).1
    exact (QXY.Dipole.ends f).2
  refine ⟨M.loc f.1,?_,mem_image.mpr ⟨_,hf,rfl⟩⟩
  have hr' : f ∈ Park.incident (Park.ends (M.blocked W)) := by
    apply Park.incident_iff.mpr
    rcases hf' with rfl|rfl
    · exact .inl (hi hy)
    exact .inr (hi hy)
  exact (hs _ (hu.rim f hr') _ (hu.lift y (hi hy)) (h.near hh)).mpr h₃

end AH.Cubic
