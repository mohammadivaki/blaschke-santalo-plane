import Plane.ImageAffine
import LpStability.SantaloPoint
import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Convex.Centroid

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory
open LpStability CurvatureImageIterations

namespace Plane

variable {n : ℕ} {K L : ConvexBody (E n)} {s : E n}

private theorem centroid_shift (h0 : HasOriginInInterior K) (x : E n) :
    Convex.centroid (translate K x : Set (E n)) = x + Convex.centroid (K : Set (E n)) := by
  rw [translate_eq_vadd]
  exact Convex.centroid_vadd_of_isCompact x K.isCompact (vol_pos_of_hasOriginInInterior h0)

/-- Center the unique solution of (2.2) at its centroid. -/
theorem centroid_image (hn : 2 ≤ n) (hs : IsSantaloPoint K s) :
    ∃! L : ConvexBody (E n), HasOriginInInterior L ∧ Convex.centroid (L : Set (E n)) = 0 ∧
      (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn (translate K (-s))
        (hasOriginInInterior_translate_neg ((santalo_iff hn).mp hs).1)) := by
  obtain ⟨hi,hc⟩ := (santalo_iff hn).mp hs
  have h0 := hasOriginInInterior_translate_neg hi
  obtain ⟨L,hL,_,hf,_⟩ := image_exists hn h0 hc
  let c := Convex.centroid (L : Set (E n))
  have hm := hasOriginInInterior_translate_neg
    (Convex.centroid_mem_interior L.convex L.isCompact ⟨0,hL⟩)
  have he : Convex.centroid (translate L (-c) : Set (E n)) = 0 := by
    rw [centroid_shift hL,neg_add_cancel]
  have hg := hasCurvatureFn_translate hn hf (-c)
  refine ⟨translate L (-c),⟨hm,he,hg⟩,?_⟩
  rintro M ⟨hM,hgM,hfM⟩
  obtain ⟨x,hx⟩ := image_unique hn h0 hm hM hg hfM
  rw [hx,centroid_shift hm,he,add_zero] at hgM
  rw [hx,hgM,translate_zero]

/-- The area and mixed-volume identities are independent of translations.
The input here may have an arbitrary Santaló point. -/
theorem image_volume (hn : 2 ≤ n) (hs : IsSantaloPoint K s) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn (translate K (-s))
      (hasOriginInInterior_translate_neg ((santalo_iff hn).mp hs).1))) :
    ConvexBody.mixedQuermassintegral 0 L K = vol K ∧ vol L ≤ vol K ∧
      (vol L = vol K ↔ ∃ x, L = translate K x) := by
  obtain ⟨hi,hc⟩ := (santalo_iff hn).mp hs
  have h0 := hasOriginInInterior_translate_neg hi
  have he := mixed_image hn h0 hf
  have ht := ConvexBody.mixedQuermassintegral_vadd 0 (0 : E n) (-s) L K
  rw [zero_vadd] at ht
  rw [vol_translate,translate_eq_vadd,ht] at he
  obtain ⟨M,hM,_,hg,hv⟩ := image_exists hn h0 hc
  obtain ⟨x,hx⟩ := image_unique hn h0 hM hL hg hf
  rw [vol_translate] at hv
  refine ⟨he,by rwa [hx,vol_translate],?_⟩
  have hh := image_volume_eq_iff hn h0 hc hL hf
  rw [vol_translate] at hh
  rw [hh]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-s+y,by rw [hy,translate_translate]⟩
  · rintro ⟨y,hy⟩
    exact ⟨s+y,by rw [hy,translate_translate,neg_add_cancel_left]⟩

/-- The curvature image with centroid at the origin. -/
def Λ (hn : 2 ≤ n) (K : ConvexBody (E n)) {s : E n} (hs : IsSantaloPoint K s) :
    ConvexBody (E n) :=
  (centroid_image hn hs).exists.choose

theorem Λ_spec (hn : 2 ≤ n) (hs : IsSantaloPoint K s) :
    HasOriginInInterior (Λ hn K hs) ∧ Convex.centroid (Λ hn K hs : Set (E n)) = 0 ∧
      (mixedVolumeContext hn).HasCurvatureFn (Λ hn K hs) (imageDensity hn (translate K (-s))
        (hasOriginInInterior_translate_neg ((santalo_iff hn).mp hs).1)) :=
  (centroid_image hn hs).exists.choose_spec

theorem santalo_linear (hn : 2 ≤ n) (hs : IsSantaloPoint K s) (T : E n ≃ₗ[ℝ] E n) :
    IsSantaloPoint (linearImage T.toLinearMap K) (T s) := by
  obtain ⟨hi,hc⟩ := (santalo_iff hn).mp hs
  have h0 := hasOriginInInterior_translate_neg hi
  have hz : IsCenter (-(n:ℝ)) (translate K (-s)) 0 :=
    ⟨h0,by rwa [neg_zero,translate_zero]⟩
  have hm := center_linearImage hn hz T
  rw [Affine.image_translate] at hm
  obtain ⟨hi',hc'⟩ := hm
  rw [neg_zero,translate_zero] at hc'
  exact (santalo_iff hn).mpr ⟨mem_interior_of_hasOriginInInterior_translate_neg hi',hc'⟩

/-- Under the centroid convention, affine covariance holds exactly. -/
theorem Λ_linear (hn : 2 ≤ n) (hs : IsSantaloPoint K s) (T : E n ≃ₗ[ℝ] E n) :
    Λ hn (linearImage T.toLinearMap K) (santalo_linear hn hs T) =
      linearImage T.toLinearMap (Λ hn K hs) := by
  let L := Λ hn K hs
  obtain ⟨hL,hc,hf⟩ := Λ_spec hn hs
  refine (centroid_image hn (santalo_linear hn hs T)).unique
    (Λ_spec hn (santalo_linear hn hs T)) ⟨hasOriginInInterior_linearImage hL,?_,?_⟩
  · have he := Convex.centroid_image_affineEquiv_of_isCompact T.toAffineEquiv
      L.isCompact (vol_pos_of_hasOriginInInterior hL)
    change Convex.centroid (linearImage T.toLinearMap (Λ hn K hs) : Set (E n)) =
      T (Convex.centroid (Λ hn K hs : Set (E n))) at he
    rwa [hc,map_zero] at he
  · have ha := image_covariance hn (hasOriginInInterior_translate_neg
      ((santalo_iff hn).mp hs).1) T hf
    have hg : ∀ (A : ConvexBody (E n)) (h : HasOriginInInterior A),
        A = linearImage T.toLinearMap (translate K (-s)) →
        (mixedVolumeContext hn).HasCurvatureFn (linearImage T.toLinearMap (Λ hn K hs))
          (imageDensity hn A h) := by
      rintro A h rfl
      exact ha
    exact hg _ _ (Affine.image_translate T K s).symm

end Plane
