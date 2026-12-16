# Hamiltonian normalized-lift scalar correction

This is a separately checked scalar draft. It does not prove or refute the full Hamiltonian identity at CDI3361–3365, and does not change the manuscript or its proposition status.

The source file is `algebraic/compact-dual-invariants/tex/main.tex` in the separate concise project. CDI1511–1516 fixes the local affine convention h(s(u),s(v))=εB(u,v). CDI1774–1791 defines n(u)=B(u,u)^(-1/2)s(u) on B(u,u)>0 and gives h(n,n)=ε. CDI3338–3345 defines the unitary Lie algebra by h(Ax,y)+h(x,Ay)=0; no traceless restriction occurs. CDI3351–3357 defines the moment-map scalar as i*h(Az,z)/h(z,z). The proof then prints h(An,n)=h(Az,z)/h(z,z) at CDI3403–3405.

The exact scaling calculation is: write n=c*z and S=c*conj(c). Then h(An,n)=S*h(Az,z) and S*h(z,z)=ε. Since ε²=1, h(z,z) is automatically nonzero, and

    h(Az,z)/h(z,z) = ε*h(An,n).

Equivalently h(An,n)=ε*h(Az,z)/h(z,z). The ε factor disappears only on the compact sign or in special zero-value cases. `normalized_scalar_ratio` proves the scalar identity without positivity; `normalized_lift_ratio` derives it from explicit scaling/linearity/normalization premises. Those are ordinary mathematical hypotheses, not newly declared axioms or an internal certificate of all geometry.

The existing `SignedCarrier.signedHermitian` uses the later convention diag(1,ε,ε), matching CDI3854–3864. The source itself discusses the noncompact global sign change at CDI3868–3873. This draft explicitly defines `sourceForm=ε*signedHermitian`, proves its coordinates diag(ε,1,1), and proves its affine restriction εB. It does not silently identify the two sign conventions.

For the counterexample take the local noncompact form diag(-1,1,1), z=n=e0=(1,0,0), and the complex-linear operator A=i*Id. The draft proves B(0,0)=1>0, e0 is exactly the prescribed inverse-square-root normalized affine lift, h(e0,e0)=-1, and the full source skew-adjoint condition for A (in fact for both signs). It computes h(Ae0,e0)=-i but the ratio is +i, proving the printed scalar equality false on this legal example. The counterexample is not based on a null vector, illegal chart point, unspecified operator, or supplied acceptance assumption.

A=i*Id is central. `central_vertical` proves its lift action is i*x; `central_residual_zero` proves the corresponding projected residual A*x - [h(Ax,x)/h(x,x)]*x is zero whenever h(x,x)≠0. Mathematically, this central action induces a zero projective fundamental field, with constant moment-map value. The Lean results here establish the vertical/residual-zero algebra; its tangent/differential interpretation is not formalized. This example cannot refute the whole Hamiltonian identity. No differential forms, Cartan identity, connection invariance, path-length claims, or full moment-map proof have been formalized here. Fixing this scalar line alone does not certify the remainder of the displayed proof.

The actual complex field, modules and signed Hermitian model remain external semantic foundations. The draft has no new axioms or sorry/admit escape and is not claimed axiom-free or Mathlib-free. It imports the copied, frozen SignedCarrier artifact and its inherited dependencies. It creates no ProofMember and makes no change to the general CH2/CP2 completion status.
