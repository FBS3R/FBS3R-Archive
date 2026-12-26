# Independent mathematical and formalization review

## Scope and evidence

Reviewed the complete supplied `source.tex` (the user-selected attached `(2)` revision) and `task.json`. This document is a source/statement audit, not by itself evidence that Lean accepted any declaration. Compilation and axiom evidence must be supplied separately. The source remains unchanged.

## Source mathematics

### Correct algebraic/analytic content

- The normalized singlet vector, explicit density matrix, Pauli trace calculation, and result `E(a,b) = -a·b` agree. Unit vectors are needed for interpreting the observables as ±1 measurements and writing the result as `-cos θ`, not for the bilinear expectation identity itself.
- The displayed section has `<n|dn> = i sin²(ϑ/2) dφ`. Consequently the manuscript's `A = -i<n|dn> = (1-cosϑ)/2 dφ` and `dA = (sinϑ/2) dϑ∧dφ` have mutually consistent signs.
- The positive coordinate flux integrates to `2π`; the normalized coordinate integral is 1. Calling this the first Chern number additionally requires identifying the chosen associated line bundle, connection, curvature convention and orientation.
- The scalar identity `Re exp(i(π-θ)) = -cos θ` is exact. The endpoint values are `U(0)=-1` and `U(π)=1`.
- The integer-charge rigidity theorem is correct on its stated domain, with all real θ in `[0,π]`. The proof at θ=0 forces odd charge, cosine evenness reduces to |q|, and Chebyshev degree excludes odd |q|≥3. Neither zero nor negative charges may be silently omitted. The result is only about the prescribed phase kernel.
- The joint probabilities `(1-αβ a·b)/4` are nonnegative for unit settings, normalized, have uniform marginals, and recover the correlation. Their identification as Born probabilities requires the spectral-projector/density-matrix calculation, not just defining a probability table by that formula.
- The four CHSH settings in the paper are unit vectors and give three correlations `-1/√2` and the fourth `+1/√2`; the displayed signed CHSH combination is `-2√2`. Its three phases `3π/4` and fourth `π/4` are consistent with the paper's positive phase convention.
- The operator identity `B²=4I-[A,A']⊗[B,B']` has the correct sign for the displayed CHSH ordering. The bound also uses Hermitian involutions, operator norms, and the tensor-product norm property.
- The Fubini–Study formula uses the convention `d_FS=arccos|<ψ,φ>|`, hence `d_FS=θ/2`; alternative metric scalings would need different notation.

### Convention and interpretation findings

**R1: Positive Wilson phase versus horizontal-lift Berry holonomy.** Source `eq:berryA`, `eq:berryholonomy` (lines 166–180). With the given section s and A=-i<s,ds>, write a lifted normalized spinor as ψ=e^{iχ}s. The usual Berry horizontal condition `<ψ,dψ>=0` gives `dχ=-A`, so the endpoint phase of the horizontal lift is `exp(-i∮A)`, not the displayed `exp(+i∮A)`. The positive expression can consistently be designated the inverse holonomy/Wilson phase or holonomy in the dual representation. This is a convention clarification, not a failure of the real-part correlation: complex conjugation leaves its real part unchanged. A formal construction must explicitly choose the action/associated representation and must not silently equate these two conventions.

**R2: A local chart integral is not a global loop formula without patching.** The north section excludes the south pole. An arbitrary loop, and especially a meridian lune boundary, may require a second section and transition terms. The notation `∮Γ A` must mean a properly patched connection calculation, or be restricted to a trivializing neighborhood. In a south chart one may use `s_S=e^{-iφ}s_N`, giving `A_S=A_N-dφ`. Flux/Stokes with integer-period ambiguity supplies the invariant exponential, but this must be constructed rather than assumed in the formalization.

**R3: Bell-lune representative is underspecified, especially at endpoints.** The definition fixes an oriented solid-angle class, and the main theorem explicitly assumes that area. This is a valid conditional representation statement. It does not itself construct a canonical curve from (a,b). For noncollinear settings extra geometry can choose meridian half-planes; for equal/opposite settings the axis inferred from a×b is unavailable. At θ=0 a hemisphere boundary has area 2π; at θ=π a constant or retraced degenerate loop has area 0. Existence of these classes is not uniqueness/canonicity of representatives. Formal proofs of a rectangle integral are not proofs that such curves are boundaries with the required global holonomy.

**R4: The 2π-spinor sentence overstates the geometric identification.** Source section `sec:hopfmap`, immediately after the Chern integral: “This is the topological origin of the sign reversal of spinors under a 2π rotation.” A horizontal loop enclosing 2π indeed has phase -1, but a general physical 2π SU(2) rotation is not its horizontal lift. Rotation about the spinor's own Bloch axis has a constant base path (solid angle zero) and nevertheless acts by -1 at 2π. Thus the displayed area example cannot establish this general identification. The double-cover statement about SU(2) is distinct from a Berry horizontal-transport statement.

**R5: Sign of charge is not measured by the real kernel.** Once F has been fixed positively, q=+1 and q=-1 remain distinct curvature choices (dual bundles), both compatible with the same real correlation. Selecting the standard positively charged bundle is an additional convention/selection, not a consequence of the correlation data. Changing base orientation changes all Chern signs. The theorem's ±1 conclusion is the correct mathematical one.

**R6: Noether dynamics require more than an invariant state.** Source `sec:noether`. Singlet diagonal SU(2) invariance and annihilation by total-spin generators are algebraic assertions. A conservation-in-time theorem needs a dynamics/Hamiltonian or action with the appropriate symmetry. None is supplied here; this is not derivable solely from the state identity.

**R7: The CHSH obstruction has probability-space hypotheses.** The hidden-variable distribution must be one common nonnegative normalized setting-independent measure, with measurable/integrable local responses. This excludes setting-dependent distributions. Deterministic ±1 responses are sufficient for the stated obstruction; general stochastic local responses can be treated by bounded responses or deterministic dilation. A pointwise four-number inequality alone is not the integrated no-factorization theorem.

**R8: “The four phases are not values of a single joint classical probability space” is too literal.** Four constant complex phases can all be defined on a one-point probability space. What is impossible is reproducing these correlations as expectations of products of one jointly defined quartet of local ±1 random variables. This distinction does not affect the paper's explicit CHSH theorem.

**R9: Decimal CHSH values are approximations.** The numerical appendix calls its 13-place decimal an “exact value” and writes equality signs. The exact value is -2√2; the displayed terminating decimal is rounded. Numerical agreement is not a proof.

## Formalization audit guardrails

The JSON expressly forbids replacing global geometry by phase definitions, weakened theorem substitutes, unreported assumptions, or an unsupported FULLY_VERIFIED status. In particular:

1. A direct cosine rigidity proof verifies the scalar theorem, not tensor powers of Hopf bundles.
2. Hopf polynomial norm and phase invariance identities do not establish surjectivity, fiber classification, principal-bundle local trivializations, CP¹≃S², or homotopy groups.
3. Defining `berryCoefficient=(1-cos t)/2` and differentiating it does not derive that coefficient from the spinor differential or construct differential forms on S².
4. A polar-coordinate flux integral is useful checked analysis, but not a manifold integration theorem or identification with a Chern class.
5. Defining `fluxPhase=exp(i*flux)` does not prove a parallel-transport holonomy formula or gauge invariance under changes of sections.
6. A singlet-vector Tsirelson bound is narrower than the paper's general Hermitian-operator norm result and must be labeled accordingly.
7. Proof of a closed-form probability table is narrower than deriving Born probabilities from projectors, unless the bridge is separately proved.
8. The required primary Chebyshev proof and secondary independent analytic proof are distinct deliverables. One theorem alias calling the other is not an independent proof.

## Preliminary Lean source inspection

At initial inspection `HopfBell/Geometry.lean` explicitly labels its limitations and correctly distinguishes real-coordinate Hopf identities, coefficient differentiation, iterated coordinate flux and an algebraically defined flux phase from full bundle holonomy. These declarations are useful partial claims and must remain mapped to those narrower statements. This review does not yet assert compiler acceptance.

## Final status of this review stage

The scalar core has no detected mathematical contradiction. Several geometric/physical identifications require explicit conventions or narrower wording as detailed above. Complete formal verification cannot be inferred from algebraic/analytic subset coverage. A final source-to-Lean and transitive axiom audit must be appended after integration.

## Integrated evidence supplied by orchestration

See the final clean build, declaration inventory, and transitive axiom audit
in this archive. The report incorporates the independent source review above,
without interpreting a passing coordinate-geometry build as verification of
global connection holonomy.
