# Formalization of `doi:10.1007/s00605-014-0651-1`

> **Version formalized** · The [journal article](https://doi.org/10.1007/s00605-014-0651-1) (2015), pp. 451–459. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Stability of the Blaschke–Santaló inequality in the plane* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Stability of the Blaschke–Santaló inequality in the plane*
- **Author** · Mohammad N. Ivaki
- **Source** · *Monatshefte für Mathematik* **177** (2015), 451–459 · [DOI 10.1007/s00605-014-0651-1](https://doi.org/10.1007/s00605-014-0651-1)
- **Copyright** · © Springer-Verlag Wien 2014.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses [lp-curvature-stability](https://github.com/mohammadivaki/lp-curvature-stability/tree/12fb7f26e1f2edfb9edcbe6e7bfe86b0709ec6d6) and its dependencies. The regularity arguments build on [curvature-image-iterations](https://github.com/mohammadivaki/curvature-image-iterations/tree/dfee9fa2e08ed186627269b8e84283a318a2e7e9/CurvatureImageIterations/PDE).
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

We first prove the [symmetric case for smooth bodies](Plane/Smooth.lean) by comparing $K$ with its curvature image $\Lambda K$. We then [pass to the limit](Plane/Limit.lean) and prove the [general case](Plane/Main.lean) by contraposition.

## Source Correspondence

[Plane.lean](Plane.lean) imports the project. The declarations belong to the namespace `Plane`. The main theorem on p. 452 is [`Plane.stability`](Plane/Main.lean).

<details>
<summary>Statements and proofs</summary>

- **§1** · We prove [linear invariance of the Banach–Mazur distance](Plane/Distance.lean) and the multiplicative inequality for origin-symmetric bodies.
- **Application, pp. 452–453** · The paper mentions the $p$-affine consequence without proof. We include the [argument](Plane/AffineSurface.lean) using the variational definition and Hölder’s inequality. The [stability estimate](Plane/AffineConsequence.lean) holds for every planar convex body when $p=1$, and for bodies with Santaló point or [centroid](Plane/CentroidPolar.lean) at the origin when $p\gt 1$. For area $\pi$ we obtain the [Hausdorff estimate](Plane/Hausdorff.lean) after an area-preserving affine transformation.
- **Theorem 1** · We deduce [Groemer’s inequality (2.1)](Plane/Groemer.lean) from the relative Bonnesen inequality applied to the ratio of the support functions.
- **Equation (2.2)** · We construct the [curvature image](Plane/ImageWeak.lean), fix its [centroid at the origin](Plane/ImageGeneral.lean) and prove [affine covariance](Plane/ImageAffine.lean).
- **Remark 2** · We prove [regularity of the curvature image](Plane/Regularity.lean) in gnomonic coordinates and [apply it at the Santaló point](Plane/ImageSmooth.lean). In the [planar case](Plane/ImageRegular.lean) the equation for the support function reduces to an ordinary differential equation.
- **Theorem 3 and Corollary 4** · We construct the [inner and outer ellipses](Plane/EllipseCorollary.lean) with the prescribed areas. A special linear map sends the outer ellipse to a disk. The ratio of the areas then bounds the Banach–Mazur distance.
- **Equation (2.3)** · We apply the affine isoperimetric inequality to the curvature image to obtain [Lutwak’s inequality](Plane/ImageWeak.lean).
- **Equations (3.1)–(3.5)** · We put $K$ in [John position](Plane/John.lean). Inequality (2.3) bounds the mixed area deficit. Groemer’s inequality and (2.2) yield the [oscillation estimate](Plane/Deviation.lean) for the affine support function of $\Lambda K$.
- **Equations (3.6) and (3.7)** · We [normalize the area](Plane/Rescale.lean) of $\Lambda K$ to $\pi$ and apply Corollary 4 twice. We return to (3.4) to [compare the two bodies](Plane/Smooth.lean) and multiply the [two bounds](Plane/Constants.lean).
- **Theorem, p. 452** · We use [smooth approximation](Plane/SmoothApprox.lean) for origin-symmetric bodies. For the [reduction on p. 458](Plane/Main.lean), we prove the planar comparison needed from Böröczky’s theorem by [two perpendicular Steiner symmetrizations](Plane/SteinerComparison.lean) and a [comparison with the difference body](Plane/Difference.lean). We apply [Meyer–Pajor’s inequality](Plane/SteinerMeyer.lean) at each symmetrization. We also prove [both conclusions of Meyer–Pajor](Plane/MeyerPajor.lean) in arbitrary dimension $n\geq 2$.

</details>

## Formalization Notes

### Equation (3.5), p. 456

The bound $64\varepsilon$ in (3.4) yields the coefficient $2^{14/3}$ in (3.5). If we keep $32\varepsilon/V(K)$ in (3.3) until $V(K)$ cancels, we obtain $32\varepsilon$ in (3.4) and the printed coefficient $2^{25/6}$ in [(3.5)](Plane/Deviation.lean).

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks the main statement, the proof dependencies and the axioms of every project declaration. It checks that the proof uses the curvature image and is independent of the alternative stability proof in `lp-curvature-stability`.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import Plane
open Plane

#check stability

#print axioms stability
```

</details>
