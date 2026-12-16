import HistoricalGramLaws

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

theorem entry_unique (p : Spine Q e f o)
    (ha : Projective.form Q e s x y a) (hb : Projective.form Q e s x y b) : a = b := by
  obtain ⟨_,_,_,one⟩ := form_value p s x y
  exact (one _ ha).trans (one _ hb).symm

theorem pair_domain (p : Spine Q e f o)
    (xx : Projective.form Q e s x x u) (yy : Projective.form Q e s y y v) :
    Projective.domain Q e s x y ↔ ¬ Origin Q u ∧ ¬ Origin Q v := by
  constructor
  · rintro ⟨d,⟨a,aa,b,bb,ab⟩,nd⟩
    obtain rfl := entry_unique p xx aa
    obtain rfl := entry_unique p yy bb
    exact live_factors p ab nd
  rintro ⟨nu,nv⟩
  obtain ⟨d,uv⟩ := p.product (form_hermitian p xx xx).1 (form_hermitian p yy yy).1
  exact ⟨d,⟨u,xx,v,yy,(p.incidence.projective_times p.moves _ _ _).mpr uv⟩,
    p.product_nonzero nu nv uv⟩

/-- The determinant and the off-diagonal product specify the two values
independently. In particular the reverse direction does not ask for a sum. -/
theorem gram_formula (p : Spine Q e f o) (anc : Anchor Q e)
    (xx : Projective.form Q e s x x u) (yy : Projective.form Q e s y y v)
    (xy : Projective.form Q e s x y a) (yx : Projective.form Q e s y x b)
    (uv : Times Q e f u v d) (nd : ¬ Origin Q d)
    (ab : Times Q e f a b c) (det : Plus Q e f c r d) :
    Projective.metric Q e s x y q t ↔ Times Q e f q d r ∧ Times Q e f t d c := by
  apply Iff.trans (quotient_iff p anc).symm
  constructor
  · rintro ⟨u',v',a',b',d',c',r',xx',yy',xy',yx',uv',_,ab',det',qd,td⟩
    obtain rfl := entry_unique p xx xx'
    obtain rfl := entry_unique p yy yy'
    obtain rfl := entry_unique p xy xy'
    obtain rfl := entry_unique p yx yx'
    obtain rfl := p.incidence.rays.single uv uv'
    obtain rfl := p.incidence.rays.single ab ab'
    obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin det det'
    exact ⟨qd,td⟩
  exact fun h => ⟨u,v,a,b,d,c,r,xx,yy,xy,yx,uv,nd,ab,det,h.1,h.2⟩

theorem readouts (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (m : Projective.metric Q e s x y q t) :
    Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t ∧
      (Origin Q t ↔ Projective.form Q e s x y o) := by
  obtain ⟨u,v,a,b,d,c,r,xx,yy,xy,yx,uv,nd,ab,det,qd,td⟩ := (quotient_iff p anc).mpr m
  have sym := form_hermitian p xy yx
  have fd := (form_hermitian p xx xx).product p (form_hermitian p yy yy) uv (comm uv)
  have fc := sym.product p (sym.reverse p) ab ab
  have ft := fixed_ratio p comm nd fd fc td
  have sum := (unit_sum p nd td qd).mp det
  refine ⟨(Seed.moves p.incidence p.moves).commute p.origin sum,
    complement_fixed p ft sum,ft,(incidence p nd sym ab td).trans ?_⟩
  exact ⟨fun h => p.pin h ▸ xy, fun h => (entry_unique p xy h).symm ▸ p.origin⟩

/-- Only the return datum is supplied. The chart, arithmetic, signs,
pairing, domain and both normalized Gram quotients are recovered together. -/
theorem from_datum (proof : cpx_datum Q) :
    ∃ (e o : X) (D : X → X → Prop) (Y : Type) (R : Y → Y → Prop)
      (G : X → Y → Prop) (E I O : Y),
      sc_pair Q D D ∧ Bridge (ProbeHit Q D) R G ∧ G e E ∧ G o O ∧
      Spine R E I O ∧ Anchor R E ∧ Abelian R E I ∧
      ∀ s x y,
        (∀ u v, Projective.form R E s x x u → Projective.form R E s y y v →
          (Projective.domain R E s x y ↔ ¬ Origin R u ∧ ¬ Origin R v)) ∧
        (∀ q t, Projective.metric R E s x y q t ↔ quotient R E I s x y q t) ∧
        (Projective.domain R E s x y ↔
          ∃ q t, quotient R E I s x y q t ∧
            (∀ z w, quotient R E I s x y z w → z=q ∧ w=t) ∧
            Plus R E I q t E ∧ Adjoint R E I q q ∧ Adjoint R E I t t ∧
            (Origin R t ↔ Projective.form R E s x y O)) := by
  have test := (cpx_exact.mp proof).1
  obtain ⟨e,o,M,base,recur,_⟩ := proof
  have frame := cpx_marked.mp ⟨base,recur⟩
  obtain ⟨_,D,N,pair,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  obtain ⟨Y,R,G,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  have proc := (uc_before base.1 pair g).mp
    ((oc_products frame).mp ((rdr_products frame).mp test))
  have comm : Abelian R E I := uc_scalar proc d de dz sep p anc
  refine ⟨e,o,D,Y,R,G,E,I,O,pair,d,de,dz,p,anc,comm,?_⟩
  intro s x y
  refine ⟨fun _ _ => pair_domain p,fun _ _ => (quotient_iff p anc).symm,?_⟩
  constructor
  · intro dom
    obtain ⟨q,t,m,one⟩ := metric_on_domain p anc dom
    exact ⟨q,t,(quotient_iff p anc).mpr m,fun z w h => one z w ((quotient_iff p anc).mp h),
      readouts p anc comm m⟩
  rintro ⟨q,t,m,_⟩
  exact reading_domain p ((quotient_iff p anc).mp m)

#print axioms entry_unique
#print axioms pair_domain
#print axioms gram_formula
#print axioms readouts
#print axioms from_datum
end HistoricalGram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

