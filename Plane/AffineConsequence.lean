import Plane.Main
import Plane.CentroidPolar
import Plane.Hausdorff
import Plane.AffineSurface

/-!
# The p-affine isoperimetric inequality, pp. 452–453

The usual area normalization is V(K) = π. The origin may be
arbitrary when p = 1. For p > 1 we use either the Santaló point
or the centroid as the origin.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory Real
open LpStability CurvatureImageIterations

namespace Plane.AffineSurface

variable {K : ConvexBody (E 2)} {p ε : ℝ} {s : E 2}

def admissible (p : ℝ) (K : ConvexBody (E 2)) : Prop :=
  p = 1 ∨ (1 < p ∧ (IsSantaloPoint K 0 ∨ Convex.centroid (K : Set (E 2)) = 0))

theorem reduction (hs : IsSantaloPoint K s) (hp : admissible p K)
    (hq : 1 / (1 + ε) ≤ quotient p K) :
    π^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
      (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) := by
  have hi := ((santalo_iff le_rfl).mp hs).1
  have h := hasOriginInInterior_translate_neg hi
  rw [← mul_one (π^2),mul_div_assoc,mul_comm,← le_div_iff₀ (by positivity)]
  refine hq.trans ?_
  rcases hp with rfl | ⟨hp,hp'⟩
  · exact one h
  rcases hp' with hz|hz
  · have hc := (santalo_iff le_rfl).mp hz
    have hu := santalo_product le_rfl hc
    rw [Planar.disk_area] at hu
    exact comparison hp hc.1 h hu
  · have h0 := Convex.centroid_mem_interior K.convex K.isCompact ⟨s,hi⟩
    rw [hz] at h0
    exact comparison hp h0 h (centroid_product h0 hz)

/-- Stability in Banach–Mazur distance with the two exponents of p. 452. -/
theorem stability :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      ∀ {K : ConvexBody (E 2)} {p ε : ℝ}, (interior (K : Set (E 2))).Nonempty →
        admissible p K → 0 < ε → ε < δ → 1 / (1+ε) ≤ quotient p K →
        BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4:ℝ) ∧
        (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2:ℝ)) := by
  obtain ⟨γ,δ,hγ,hδ,H⟩ := Plane.stability
  refine ⟨γ,δ,hγ,hδ,?_⟩
  intro K p ε hi hp he he' hq
  obtain ⟨s,hs,_⟩ := exists_unique_santalo le_rfl hi
  exact H hs he he' (reduction hs hp hq)

/-- The Hausdorff form for area π. For origin-symmetric bodies the linear
map alone gives the bound of order ε^(1/2). -/
theorem hausdorff_stability :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      ∀ {K : ConvexBody (E 2)} {p ε : ℝ}, vol K = π →
        admissible p K → 0 < ε → ε < δ → 1 / (1+ε) ≤ quotient p K →
        (∃ (A : E 2 ≃ₗ[ℝ] E 2) (x : E 2), |LinearMap.det A.toLinearMap| = 1 ∧
          dist (translate (linearImage A.toLinearMap K) x) (unitBall 2) ≤ γ * ε ^ (1/4:ℝ)) ∧
        (IsOriginSymmetric K → ∃ A : E 2 ≃ₗ[ℝ] E 2, |LinearMap.det A.toLinearMap| = 1 ∧
          dist (linearImage A.toLinearMap K) (unitBall 2) ≤ γ * ε ^ (1/2:ℝ)) := by
  obtain ⟨γ,δ,hγ,hδ,H⟩ := stability
  refine ⟨2*γ,δ,by positivity,hδ,?_⟩
  intro K p ε hv hp he he' hq
  obtain ⟨hu,hs⟩ := H (Negative.interior_nonempty (hv.trans Planar.disk_area.symm)) hp he he' hq
  constructor
  · obtain ⟨A,x,hd,_,h⟩ := hausdorff hv (by positivity) hu
    exact ⟨A,x,hd,by rwa [mul_assoc]⟩
  · intro hsym
    obtain ⟨A,x,hd,hx,h⟩ := hausdorff hv (by positivity) (hs hsym)
    rw [hx hsym,translate_zero] at h
    exact ⟨A,hd,by rwa [mul_assoc]⟩

end Plane.AffineSurface
