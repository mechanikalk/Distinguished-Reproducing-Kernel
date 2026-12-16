import HistoricalGramRecovery

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}


namespace HistoricalGram
variable {s : Bool} {q r : X}

/-- Clear the pole norm only. The first diagonal may be zero. -/
theorem cancel_pole (p : Spine Q e f o) (nv : ¬ Origin Q v)
    (uv : Times Q e f u v d) (rv : Times Q e f r v a) :
    Times Q e f q d a ↔ Times Q e f q u r := by
  constructor
  · intro qd
    obtain ⟨z,qu⟩ := p.product (product_axes qd).1 (product_axes uv).1
    have eq := p.cancel_right nv (p.associate qu uv qd) rv
    exact eq ▸ qu
  intro qu
  obtain ⟨z,qd⟩ := p.product (product_axes qu).1 (product_axis uv)
  have eq := p.mul_assoc qu uv rv qd
  exact eq.symm ▸ qd

theorem residual_fixed (p : Spine Q e f o) (fc : Adjoint Q e f c c)
    (fu : Adjoint Q e f u u) (s : Plus Q e f c r u) : Adjoint Q e f r r := by
  have ops := Seed.moves p.incidence p.moves
  have rr := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  obtain ⟨z,rz⟩ := adjoint_exists p rr
  obtain ⟨w,cw⟩ := ops.sum_exists p.origin fc.1 rz.1
  have eq := adjoint_unique p (fc.add p rz s cw) fu
  subst w
  exact (ops.cancel p.origin cw s) ▸ rz

/-- Signed orthogonal decomposition of the two-row Gram data.
u,v,a,b are Hxx,Hyy,Hxy,Hyx. The unique coefficient k solves a = kv.
With l its adjoint, the discarded norm m is both kb and al.
The retained norm r satisfies m+r=u. The products c,d,g are ab,uv,rv.
The final equivalence recovers the readings from the two norm ratios. -/
theorem split_norms (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (xx : Projective.form Q e s x x u) (yy : Projective.form Q e s y y v)
    (xy : Projective.form Q e s x y a) (yx : Projective.form Q e s y x b)
    (nv : ¬ Origin Q v) :
    ∃ k l m r c d g,
      Times Q e f k v a ∧ (∀ z, Times Q e f z v a → z=k) ∧
      Adjoint Q e f k l ∧ Times Q e f v l b ∧
      Times Q e f k b m ∧ Times Q e f a l m ∧ Plus Q e f m r u ∧
      Adjoint Q e f m m ∧ Adjoint Q e f r r ∧
      Times Q e f a b c ∧ Times Q e f u v d ∧ Times Q e f m v c ∧
      Times Q e f r v g ∧ Plus Q e f c g d ∧
      (¬ Origin Q u → ∀ q t, Projective.metric Q e s x y q t ↔
        Times Q e f q u r ∧ Times Q e f t u m) := by
  have fu := form_hermitian p xx xx
  have fv := form_hermitian p yy yy
  have adj := form_hermitian p xy yx
  obtain ⟨k,rk,kv,one⟩ := p.divide_right fv.1 nv adj.radial
  obtain ⟨l,kl⟩ := adjoint_exists p rk
  obtain ⟨w,vl⟩ := p.product fv.1 kl.1
  have eq := adjoint_unique p (kl.product p fv kv vl) adj
  subst w
  obtain ⟨m,kb⟩ := p.product rk adj.1
  have al := p.associate kv vl kb
  have fm := kl.product p (adj.reverse p) kb al
  obtain ⟨r,mr⟩ := (Seed.moves p.incidence p.moves).solve p.origin fm.1 fu.1
  have fr := residual_fixed p fm fu mr
  obtain ⟨c,ab⟩ := p.product (product_axis kv) adj.1
  obtain ⟨d,uv⟩ := p.product fu.1 fv.1
  have mv := p.associate al (comm vl) ab
  obtain ⟨g,rv⟩ := p.product fr.1 fv.1
  have det := p.right_dist mr mv rv uv
  refine ⟨k,l,m,r,c,d,g,kv,one,kl,vl,kb,al,mr,fm,fr,ab,uv,mv,rv,det,?_⟩
  intro nu q t
  exact (gram_formula p anc xx yy xy yx uv (p.product_nonzero nu nv uv) ab det).trans
    (and_congr (cancel_pole p nv uv rv) (cancel_pole p nv uv mv))

/-- The quantities exist from the datum for all chart pairs and both
signs. The iff requires a nonnull point as well as a nonnull pole. -/
theorem projected_from_datum (proof : cpx_datum Q) :
    ∃ (e o : X) (D : X → X → Prop) (Y : Type) (R : Y → Y → Prop)
      (G : X → Y → Prop) (E I O : Y),
      sc_pair Q D D ∧ Bridge (ProbeHit Q D) R G ∧ G e E ∧ G o O ∧
      Spine R E I O ∧ Anchor R E ∧ Abelian R E I ∧
      ∀ s x y, ∃ u v a b,
        Projective.form R E s x x u ∧ Projective.form R E s y y v ∧
        Projective.form R E s x y a ∧ Projective.form R E s y x b ∧
        (Projective.domain R E s x y ↔ ¬ Origin R u ∧ ¬ Origin R v) ∧
        (¬ Origin R v → ∃ k l m r c d g,
          Times R E I k v a ∧ (∀ z, Times R E I z v a → z=k) ∧
          Adjoint R E I k l ∧ Times R E I v l b ∧
          Times R E I k b m ∧ Times R E I a l m ∧ Plus R E I m r u ∧
          Adjoint R E I m m ∧ Adjoint R E I r r ∧
          Times R E I a b c ∧ Times R E I u v d ∧ Times R E I m v c ∧
          Times R E I r v g ∧ Plus R E I c g d ∧
          (¬ Origin R u → ∀ q t, Projective.metric R E s x y q t ↔
            Times R E I q u r ∧ Times R E I t u m)) := by
  obtain ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,_⟩ := from_datum proof
  refine ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,?_⟩
  intro s x y
  obtain ⟨u,_,xx,_⟩ := form_value p s x x
  obtain ⟨v,_,yy,_⟩ := form_value p s y y
  obtain ⟨a,_,xy,_⟩ := form_value p s x y
  obtain ⟨b,_,yx,_⟩ := form_value p s y x
  exact ⟨u,v,a,b,xx,yy,xy,yx,pair_domain p xx yy,split_norms p anc comm xx yy xy yx⟩

#print axioms cancel_pole
#print axioms residual_fixed
#print axioms split_norms
#print axioms projected_from_datum
end HistoricalGram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

