# Geometric proof audit

1. **Principal-circle data in a concrete topological model.** The total space
   is the subtype of normalized complex pairs and the base the subtype of unit
   real triples. The projection is continuous, open, and surjective, and its
   fibers are exactly the orbits of the free continuous Mathlib Circle action.
   Explicit north and south product homeomorphisms cover the base, commute with
   projection, and intertwine phase multiplication. These are topological
   bundle data; no abstract smooth principal-bundle instance is asserted.
2. **Berry form.** The ambient real formula Im⟨ψ,dψ⟩ evaluates to one on the
   vertical generator iψ and is invariant under constant phase; it determines
   the horizontal complement in the real tangent model. In both spherical
   sections the coefficients are calculated from the actual derivatives of
   spinor components, with overlap shift −dφ and equal curvature. The two
   smooth-coordinate expressions on the relevant pole charts are not the
   construction of an abstract global manifold differential form.
3. **Transport on the chosen loop.** Define the base path first using the
   actual meridians. The lift must continuously project to it, remain unit and
   have horizontal tangent off the corner; all three are proved. The endpoint
   multiplier is extracted from the lifted spinor, not defined by the
   expected flux. Its inverse, the paper's positive convention, equals the
   separately computed curvature phase. Chart-interior geometry and outward
   oriented Jacobian justify which density is integrated. The regularized
   boundary integral limit and the actual lifted endpoint are related by
   proof, not treated as identical by definition.
4. **Gauge and path dependence.** For a scalar transport equation in a
   trivialization with continuous coefficient, proofs establish existence,
   uniqueness, composition, reversal, and a change of gauge by an exact
   derivative, with the integer-period gauge case. This is not a theorem
   about all admissible globally patched paths or a proof of uniqueness
   among arbitrary normalized geometric lifts through the poles. The latter
   requires proving that the relative phase is regular on each segment and
   gluing constancy at the vertex.
5. **Charge.** The actual Circle power maps have unique lifted winding q.
   The normalized coordinate curvature flux is proved equal to that
   winding, and tensor/dual laws hold for transition factors and local
   coefficients. Integer powers of the explicit meridian endpoint satisfy
   the geometric phase formula and the existing scalar rigidity. A global
   line bundle built from each clutching function, isomorphisms to its
   tensor and dual powers, and cohomological c₁ identification are distinct
   open verification obligations.
6. **No substituted object.** None of the meridian results infers the
   meridian phase from a latitude. None of the statements extrapolates the
   specialized calculation to an arbitrary spanning surface or declares a
   topological class merely by normalizing the coordinate integral.

The complete dependency and source maps accompany this audit. Actual compiler
acceptance and axiom dependencies are reported separately in the logs.
