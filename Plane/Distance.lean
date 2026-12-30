import LpStability.BanachAttainment
import LpStability.PlanarSymmetric

/-!
# Multiplicativity of the Banach–Mazur distance
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {n : ℕ} {K L D : ConvexBody (E n)}


open private image_translate image_dilation from LpStability.BanachMazur

theorem symmetric_scale (hs : IsOriginSymmetric K) (a : ℝ) : IsOriginSymmetric (a • K) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,hs _ hx,smul_neg _ _⟩

private theorem center_le (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L)
    {x y : E n} (h : translate K x ≤ translate L y) : K ≤ L := by
  intro u hu
  have hh {v : E n} (hv : v ∈ K) : v + x - y ∈ L :=
    mem_translate.mp (h (show v + x ∈ translate K x from ⟨v,hv,rfl⟩))
  have hz := L.convex (hh hu) (ht _ (hh (hs _ hu))) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : (1/2:ℝ) • (u+x-y) + (1/2:ℝ) • -(-u+x-y) = u := by module
  rwa [he] at hz

private theorem scale_shift (K : ConvexBody (E n)) (x : E n) (a : ℝ) :
    a • translate K x = translate (a • K) (a • x) := by
  ext u
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨a • z,⟨z,hz,rfl⟩,(smul_add a z x).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z + x,⟨z,hz,rfl⟩,smul_add a z x⟩

theorem centered_factor (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L)
    {b : ℝ} (hb : IsFactor K L b) :
    ∃ T : E n ≃ₗ[ℝ] E n, K ≤ linearImage T.toLinearMap L ∧ linearImage T.toLinearMap L ≤ b • K := by
  obtain ⟨_,T,x,y,hi,ho⟩ := hb
  rw [image_translate] at hi ho
  rw [scale_shift] at ho
  have h : IsOriginSymmetric (linearImage T.toLinearMap L) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨-u,ht _ hu,map_neg T u⟩
  exact ⟨T,center_le hs h hi,center_le h (symmetric_scale hs b) ho⟩

theorem scale_mono (a : ℝ) (h : K ≤ L) : a • K ≤ a • L := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,h hx,rfl⟩

private theorem factor_right (T : E n ≃ₗ[ℝ] E n) {a : ℝ} (h : IsFactor K L a) :
    IsFactor K (linearImage T.toLinearMap L) a := by
  obtain ⟨ha,A,x,y,hi,ho⟩ := h
  refine ⟨ha,T.symm.trans A,x,T y,?_⟩
  rw [← image_translate T L y,← linearImage_comp,
    show (T.symm.trans A).toLinearMap.comp T.toLinearMap = A.toLinearMap by
      apply LinearMap.ext
      intro z
      exact congrArg A (T.symm_apply_apply z)]
  exact ⟨hi,ho⟩

theorem linear_right (T : E n ≃ₗ[ℝ] E n) :
    BanachMazur K (linearImage T.toLinearMap L) = BanachMazur K L := by
  apply congrArg sInf
  ext c
  refine ⟨fun h ↦ ?_,factor_right T⟩
  have hh := factor_right T.symm h
  rwa [← linearImage_comp,T.symm_comp,linearImage_id] at hh

theorem compose_general (hL : HasOriginInInterior L) (hs : IsOriginSymmetric L)
    (hD : HasOriginInInterior D) (hsD : IsOriginSymmetric D)
    {a : ℝ} (ha : 1 ≤ a) (A : E n ≃ₗ[ℝ] E n)
    (hi : K ≤ linearImage A.toLinearMap L) (ho : linearImage A.toLinearMap L ≤ a • K) :
    BanachMazur K D ≤ a * BanachMazur L D := by
  have hb := banachMazur_attained (K := L) (L := D) ⟨0,hL⟩
    ⟨0,hD⟩
  obtain ⟨T,ht,ht'⟩ := centered_factor hs hsD hb
  apply IsFactor.bound
  refine ⟨one_le_mul_of_one_le_of_one_le ha hb.1,T.trans A,0,0,?_⟩
  rw [neg_zero,translate_zero,translate_zero,show (T.trans A).toLinearMap = A.toLinearMap.comp T.toLinearMap
    by rfl,linearImage_comp]
  refine ⟨hi.trans (Set.image_mono ht),le_trans (b := linearImage A.toLinearMap
      (BanachMazur L D • L)) (Set.image_mono ht') ?_⟩
  rw [image_dilation,mul_comm a,← smul_smul]
  exact scale_mono _ ho

theorem multiplicative (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hD : HasOriginInInterior D) (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L)
    (hsD : IsOriginSymmetric D) :
    BanachMazur K D ≤ BanachMazur K L * BanachMazur L D := by
  have h := banachMazur_attained (K := K) (L := L) ⟨0,hK⟩ ⟨0,hL⟩
  obtain ⟨A,hi,ho⟩ := centered_factor hs ht h
  exact compose_general hL ht hD hsD h.1 A hi ho

theorem compose_bound (hL : HasOriginInInterior L) (hs : IsOriginSymmetric L)
    {a : ℝ} (ha : 1 ≤ a) (A : E n ≃ₗ[ℝ] E n)
    (hi : K ≤ linearImage A.toLinearMap L) (ho : linearImage A.toLinearMap L ≤ a • K) :
    BanachMazur K (unitBall n) ≤ a * BanachMazur L (unitBall n) :=
  compose_general hL hs (hasOriginInInterior_unitBall n) (isOriginSymmetric_unitBall n) ha A hi ho

theorem bm_mul (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L) :
    BanachMazur K (unitBall n) ≤ BanachMazur K L * BanachMazur L (unitBall n) :=
  multiplicative hK hL (hasOriginInInterior_unitBall n) hs ht (isOriginSymmetric_unitBall n)

theorem support_factor {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hi : a • K ≤ L) (ho : L ≤ b • K) :
    ∃ T : E n ≃ₗ[ℝ] E n, K ≤ linearImage T.toLinearMap L ∧ linearImage T.toLinearMap L ≤ (b/a) • K := by
  let T : E n ≃ₗ[ℝ] E n := LinearEquiv.smulOfUnit (Units.mk0 a⁻¹ (inv_pos.mpr ha).ne')
  have he : linearImage T.toLinearMap L = a⁻¹ • L := by ext; rfl
  refine ⟨T,?_⟩
  rw [he]
  have hl := scale_mono a⁻¹ hi
  rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at hl
  refine ⟨hl,?_⟩
  rw [div_eq_inv_mul,← smul_smul]
  exact scale_mono _ ho

end Plane
