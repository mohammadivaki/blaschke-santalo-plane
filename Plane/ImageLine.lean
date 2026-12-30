import CurvatureImageIterations.PDE.CaffarelliSmoothness
import LpStability.Basic

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
open Set Metric Filter MeasureTheory InnerProductSpace TauCeti
open LpStability CurvatureImageIterations

namespace Plane

private def line : E 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun x := WithLp.toLp 2 fun _ ↦ x
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]

private def interval (x y : E 1) : Set (E 1) := line ⁻¹' uIcc (line x) (line y)

private theorem length (x y : E 1) :
    volume (interval x y) = ENNReal.ofReal ‖x - y‖ := by
  rw [interval,line.measurePreserving.measure_preimage measurableSet_uIcc.nullMeasurableSet,
    Real.volume_interval,← map_sub,← Real.norm_eq_abs,line.norm_map,norm_sub_rev]

/-- In dimension one the gradient on an interval covers the segment
between its endpoint values. The Monge–Ampère measure bounds its length. -/
theorem derivative_bound {u : E 1 → ℝ} (hc : ConvexOn ℝ univ u) (hd : ContDiff ℝ 1 u)
    {g : E 1 → ℝ} {M : ℝ} (hp : 0 < M) (hg : ∀ x, g x ≤ M)
    (hma : mongeAmpereMeasure (volume : Measure (E 1)) (fun y ↦ (u y : EReal)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) (x y : E 1) :
    ‖∇ u x - ∇ u y‖ ≤ M * ‖x-y‖ := by
  have he : Convex ℝ {p : E 1 × ℝ | (u p.1 : EReal) ≤ p.2} := by
    intro ⟨a,r⟩ ha ⟨b,t⟩ hb s d hs hd' hsum
    simp only [Set.mem_ofPred_eq,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,
      EReal.coe_le_coe_iff] at ha hb ⊢
    exact (hc.2 (mem_univ a) (mem_univ b) hs hd' hsum).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hd'))
  have hG : Continuous (∇ u) :=
    (toDual ℝ (E 1)).symm.continuous.comp (hd.continuous_fderiv one_ne_zero)
  let G := line ∘ (∇ u) ∘ line.symm
  have hg' : Continuous G := line.continuous.comp (hG.comp line.symm.continuous)
  have hsub : interval (∇ u x) (∇ u y) ⊆
      subgradientImage (innerₗ (E 1)) (fun y ↦ (u y : EReal)) (interval x y) := by
    intro z hz
    have h1 : line z ∈ uIcc (G (line x)) (G (line y)) := by
      simpa only [G,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using
        (show line z ∈ uIcc (line (∇ u x)) (line (∇ u y)) from hz)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_uIcc hg'.continuousOn h1
    refine (mem_subgradientImage_iff _).mpr ⟨line.symm t,?_,?_⟩
    · simpa only [interval,Set.mem_preimage,LinearIsometryEquiv.apply_symm_apply] using ht
    · have h2 : ∇ u (line.symm t) = z := line.injective ht'
      rw [← h2]
      have h3 := gradient_toReal_mem_subdifferential he (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top (u (line.symm t)))
        (by simpa only [EReal.toReal_coe] using hd.differentiable one_ne_zero (line.symm t))
      simpa only [EReal.toReal_coe] using h3
  have hm : MeasurableSet (interval x y) := measurableSet_uIcc.preimage line.continuous.measurable
  have h := measure_mono (μ := volume) hsub
  have ha := congrArg (fun μ : Measure (E 1) ↦ μ (interval x y)) hma
  rw [mongeAmpereMeasure_apply volume he (fun _ ↦ EReal.coe_ne_bot _)
      Measure.AbsolutelyContinuous.rfl hm,withDensity_apply _ hm] at ha
  rw [show {y : E 1 | (u y : EReal) ≠ ⊤} = univ by ext; simp,interior_univ,inter_univ] at ha
  have h' := (h.trans ha.le).trans (setLIntegral_mono' hm fun t _ ↦ ENNReal.ofReal_le_ofReal (hg t))
  rw [setLIntegral_const,length,length,← ENNReal.ofReal_mul hp.le] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'

end Plane
