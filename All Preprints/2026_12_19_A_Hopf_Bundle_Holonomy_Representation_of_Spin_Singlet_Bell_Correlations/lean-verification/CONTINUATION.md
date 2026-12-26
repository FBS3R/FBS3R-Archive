# Continuation checkpoint

The baseline and the full v0.2 source must remain unchanged when replaying
this checkpoint; extend in new modules and compare audited declarations.

1. Complete uniqueness of admissible geometric meridian lifts. For two lifts
   over the same base path use the verified unique phase in each fiber.
   Prove the phase regular on each arm via the verified trivializations or
   via the Hermitian pairing of the unit lifts. Derive constancy from
   horizontality and glue endpoints by continuity. The currently verified
   scalar uniqueness is on a single trivialization, not this theorem.
2. Generalize from the explicit representative. Formalize a class of
   oriented piecewise smooth loops and admissible spanning chains. Define
   transport by a chart subdivision using the proved phase rule, and prove
   refinement, gauge and initial-fiber independence. The rectangular Stokes
   proof and its regularized meridian limit do not establish this global
   theorem. A spanning-chain comparison needs the degree/integer flux
   theorem for the sphere. The pinned library was inspected for a directly
   usable global Stokes/Chern bridge; the implemented proof uses a
   specialized coordinate calculation rather than assuming one.
3. Build the associated line bundle with the verified equatorial transition,
   or prove an equivalent clutching construction in Lean. Identify the
   unique lift winding with an independently defined c₁, derive the tensor
   and dual isomorphisms and induced connection/curvature and transport.
   Do not substitute verified transition identities for bundle isomorphisms.
4. Discharge the independent smooth manifold/topological and intrinsic
   Fubini–Study claims listed in `remaining_obligations.json`. The topological
   normalized-phase quotient is verified; the other constructions are not
   supplied by a change of notation.

The orientation convention is fixed in the separate author note. The
positive exponent is inverse to the ordinary horizontal endpoint under
that convention. This is neither a numerical discrepancy in the correlation
nor a license to silently change the original source.
