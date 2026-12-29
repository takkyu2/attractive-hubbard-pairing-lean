module

public import Pairing.CutSchedule

/-! # Exact recentering of the cuts away from the end of the clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock


variable {X : Type} [Fintype X] {n m k l : ℕ}
  {F : Fin n → Single X} {c : Cuts X n k} {C : Fin m → Single X} {d : Cuts X m l}

def Cuts.suffix (c : Cuts X n k) (r : ℕ) : Cuts X (n+r) k :=
  ⟨Fin.castAdd r ∘ c.v,Fin.castAdd r ∘ c.w,c.x,c.y⟩

theorem Cuts.holds.suffix (h : c.holds F) (r : ℕ) :
    (c.suffix r).holds (Fin.append F (fun _ : Fin r => 1)) := by
  unfold Cuts.holds at h ⊢
  have hr : StrictMono (Fin.castAdd r : Fin n → Fin (n+r)) := fun _ _ hi => hi
  refine ⟨hr.comp h.up,hr.comp h.down,fun i j => hr.injective.ne (h.apart i j),
    fun i => (Fin.append_left ..).trans (h.create i),
    fun j => (Fin.append_left ..).trans (h.destroy j),?_⟩
  intro t
  refine Fin.addCases (fun i hi hj => ?_) (fun i _ _ => Fin.append_right ..) t
  rw [Fin.append_left]
  exact h.rest _ (fun j e => hi j (congrArg (Fin.castAdd r) e))
    (fun j e => hj j (congrArg (Fin.castAdd r) e))

theorem forward_shift (M : Op X) (x y : Fin k → X) (C : Fin m → Single X) (a b r : ℕ) :
    (runTime M (Fin.append (tupleFields a b x C y) (fun _ : Fin r => 1))).trace =
      (runTime M (tupleFields (r+a) b x C y)).trace := by
  have hz : runTime M (fun _ : Fin r => 1) = M^r := by
    simp only [runTime,twin_one,mul_one,ordered,List.ofFn_const,List.prod_replicate]
  rw [run_append,hz,trace_mul_comm,run_tuple,run_tuple,pow_add]
  simp only [Matrix.mul_assoc]

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem suffix_price (x y : Fin k → X) (hc : d.holds C) (a b r : ℕ) :
    cutMass δ t U μ β i ((splice a b x d y).suffix r) =
      cutMass δ t U μ β i (splice (r+a) b x d y) := by
  have he : spanCount k m a b + r = spanCount k m (r+a) b := by
    unfold spanCount
    omega
  rw [cuts_value _ _ _ _ _ _ ((splice_ok a b x hc y).suffix r),
    cuts_value _ _ _ _ _ _ (splice_ok (r+a) b x hc y)]
  rw [staged,staged,← runTime,← runTime,congrArg dt he]
  exact forward_shift ..

/-- Place the entire field string with a free suffix of r steps, without
moving the origin across any of its fields. -/
def inset (θ : ℝ) (n r : ℕ) (x : Fin k → X) (d : Cuts X m l) (y : Fin k → X) :=
  (splice (long k m θ n - r) (short θ n) x d y).suffix r

theorem inset_price (x y : Fin k → X) (hc : d.holds C) {θ : ℝ} {r : ℕ}
    (hr : r ≤ long k m θ n) :
    cutMass δ t U μ β i (inset θ n r x d y) = cutMass δ t U μ β i (aligned θ n x d y) := by
  rw [inset,suffix_price δ t U μ β i x y hc, Nat.add_sub_of_le hr]
  rfl

theorem inset_time {θ : ℝ} {r : ℕ} (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hn : 4*k+2*m ≤ n) (hr : r ≤ long k m θ n) :
    spanCount k m (long k m θ n - r) (short θ n) + r = n := by
  have he := split_time k m h hn
  unfold spanCount at *
  omega

end AH.Sweep
