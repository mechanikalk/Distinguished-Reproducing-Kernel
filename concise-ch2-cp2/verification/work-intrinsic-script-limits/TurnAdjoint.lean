import ScriptEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle
variable {Q : X → X → Prop} {a b c d t u v x y z : X}

theorem scalar_adjoint (p : Spine Q e f o) (ab : Abelian Q e f)
    (adj : Adjoint Q e f t v)
    (sa : ProjectiveScale Q e t a b) (sc : ProjectiveScale Q e v c d) (r : X) :
    Projective.pairing Q e b c r ↔ Projective.pairing Q e a d r := by
  obtain ⟨_,_,ac,_⟩ := pair_value p a c
  obtain ⟨_,_,ca,_⟩ := pair_value p c a
  obtain ⟨_,xt⟩ := p.product adj.radial ac.1
  obtain ⟨_,vs⟩ := p.product adj.1 ca.1
  have bc := scale_pairing_left p sa ac xt
  have da := scale_pairing_left p sc ca vs
  have right := (adj.reverse p).product p (pair_hermitian p ca ac) vs (ab xt)
  obtain ⟨_,_,ad,_⟩ := pair_value p a d
  obtain rfl := adjoint_unique p (pair_hermitian p da ad) right
  exact ⟨fun h => (pair_unique p bc h) ▸ ad,fun h => (pair_unique p ad h) ▸ bc⟩

theorem turn_total (p : Spine Q e f o) (rt : Radial Q e t) (x : X) :
    ∃ y, TurnExchange Q e f t x y := by
  obtain ⟨u,h⟩ := exchange_total p x
  obtain ⟨y,sy⟩ := scale_full p rt u
  exact ⟨y,u,h,sy⟩

/-- Scalar adjunction and adjunction on the entire family of exchanges
    determine each other. Testing the unit is enough for the reverse. -/
theorem turn_adjoint (p : Spine Q e f o) (ab : Abelian Q e f) (t v : X) :
    let T := TurnExchange Q e f
    Adjoint Q e f t v ↔ (∀ x, ∃ y, T t x y) ∧ (∀ x, ∃ y, T v x y) ∧
      ∀ a b c d r, T t a b → T v c d →
        (Projective.pairing Q e b c r ↔ Projective.pairing Q e a d r) := by
  intro T
  constructor
  · intro adj
    refine ⟨turn_total p adj.radial,turn_total p adj.1,?_⟩
    rintro a b c d r ⟨w,hw,sw⟩ cd
    obtain ⟨q,hq⟩ := exchange_total p d
    exact (scalar_adjoint p ab adj sw ((slide p hq).mp cd) r).trans (exchange_pair p hw hq r).symm
  rintro ⟨left,right,test⟩
  obtain ⟨_,_,_,st⟩ := left e
  obtain ⟨_,_,_,sv⟩ := right e
  have fix {s} (rs : Radial Q e s) : ProjectiveScale Q e s e s := by
    obtain ⟨_,g,ge⟩ := p.moves.dilations s rs
    exact ⟨rs,_,s,g,ge,ge,fun _ => Iff.rfl⟩
  obtain ⟨w,h⟩ := exchange_total p e
  obtain ⟨q,k⟩ := exchange_total p v
  have wt : T t w t := ⟨e,exchange_reverse h,fix st.1⟩
  have eq : T v e q := (slide p (exchange_reverse k)).mpr (fix sv.1)
  have wq := (test w t e q t wt eq).mp (p.unit_pair st.1)
  have ev := (exchange_pair p h k t).mpr wq
  exact (pair_hermitian p (p.unit_pair sv.1) ev).reverse p

/-- For every emitted label, reversing its two inputs reads precisely
    the adjoint of its operator, without assuming a transpose law. -/
theorem transpose_iff (law : ReturnsAt K e f o) (entry : K x y t) (v : X) :
    let Q := Links K
    let T := TurnExchange Q e f
    K y x v ↔ (∀ a, ∃ b, T t a b) ∧ (∀ a, ∃ b, T v a b) ∧
      ∀ a b c d r, T t a b → T v c d →
        (Projective.pairing Q e b c r ↔ Projective.pairing Q e a d r) := by
  intro Q T
  obtain ⟨p,_,ab,ag⟩ := Release.geometry law
  refine Iff.trans ?_ (turn_adjoint p ab t v)
  exact ⟨Cycle.flip law entry,fun h => (ag y x v).mpr (reverse_compact p ((ag x y t).mp entry) h)⟩


open PencilMoves (product_axis)

/-- The product of any two exchanges in the family, in the indicated order. -/
theorem turn_mul (law : ReturnsAt K e f o) {t u d : X} (mul : Times (Links K) e f t u d) (x z : X) :
    (∃ y, TurnExchange (Links K) e f t x y ∧ TurnExchange (Links K) e f u y z) ↔
      ProjectiveScale (Links K) e d x z := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry law
  have ut := ab mul
  obtain ⟨rt,ru⟩ := product_axes mul
  obtain ⟨_,_,gx⟩ := p.cover x
  constructor
  · rintro ⟨y,xy,v,h,vz⟩
    obtain ⟨_,_,ta,tb,gv⟩ := scaled_axes p gx ((slide p h).mp xy)
    obtain ⟨_,_,ua,ub,gz⟩ := scaled_axes p gv vz
    exact (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨product_axis mul,_,_,_,_,gx,p.associate ut ta ua,p.associate ut tb ub,gz⟩
  intro xz
  obtain ⟨v,xv⟩ := scale_full p rt x
  obtain ⟨y,h⟩ := exchange_total p v
  obtain ⟨_,_,ta,tb,gv⟩ := scaled_axes p gx xv
  obtain ⟨_,_,da,db,gz⟩ := scaled_axes p gx xz
  refine ⟨y,(slide p (exchange_reverse h)).mpr xv,v,exchange_reverse h,?_⟩
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨ru,_,_,_,_,gv,mul_chain p ut ta da,mul_chain p ut tb db,gz⟩

/-- Each diagonal value has an actual self-adjoint operator square root.
    The same exchange family also contains a comparison-preserving skew
    operator of order four on rows. Both witnesses come from the unit. -/
theorem paired_squares (p : Repeat.Law K e f o) :
    let Q := Links K
    let T := TurnExchange Q e f
    (∀ x d, K x x d → ∃ u t, K u e t ∧ K e u t ∧
      (∀ a, ∃ b, T t a b) ∧
      (∀ a b c h r, T t a b → T t c h →
        (Projective.pairing Q e b c r ↔ Projective.pairing Q e a h r)) ∧
      ∀ a c, (∃ b, T t a b ∧ T t b c) ↔ ProjectiveScale Q e d a c) ∧
    ∃ z i j, K z e i ∧ K e z j ∧ K i j o ∧ i ≠ j ∧
      (∀ a, ∃ b, T i a b) ∧
      (∀ a b c h r, T i a b → T i c h → (K a c r ↔ K b h r)) ∧
      (∀ a b c h r s, T i a b → T i c h → Projective.pairing Q e b c r →
        Projective.pairing Q e a h s → Plus Q e f r s o) ∧
      ∀ a c, ((∃ b, T i a b ∧ T i b c) ↔ IntrinsicSum Q a c o) ∧
        ((∃ b h k, T i a b ∧ T i b h ∧ T i h k ∧ T i k c) ↔ SameRow Q a c) := by
  intro Q T
  have law := ((Repeat.criterion K).mp p).1
  obtain ⟨sym,z,i,j,zi,zj,ij,ne,polar⟩ := unit_column p
  constructor
  · intro x d k
    obtain ⟨u,t,_,ut,tu,tt,de⟩ := sym x d k
    obtain ⟨total,_,adj⟩ := (transpose_iff law ut t).mp tu
    have sq := diagonal_read law (Temperature.diagonal law k).1 (Cycle.flip law ut tu) tt de
    exact ⟨u,t,ut,tu,total,adj,turn_mul law sq⟩
  obtain ⟨total,keep,skew⟩ := (column_operator law i).mp ⟨j,z,zi,zj,ij⟩
  have test := (Cycle.output_iff law).mpr polar
  exact ⟨z,i,j,zi,zj,ij,ne,total,keep,skew,fun _ _ =>
    ⟨exchange_twice law test,exchange_four law test⟩⟩

#print axioms scalar_adjoint
#print axioms turn_total
#print axioms turn_adjoint
#print axioms transpose_iff
#print axioms turn_mul
#print axioms paired_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
