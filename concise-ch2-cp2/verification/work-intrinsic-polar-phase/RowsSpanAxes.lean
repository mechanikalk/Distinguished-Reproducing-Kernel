import RowsSpanGraph

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsSpan
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Grid Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b x y z w u v t : X}

/-- Transfer an intrinsic sum along an equality of output rows. -/
theorem rows_span_replace (p : Spine Q e f o)
    (sum : IntrinsicSum Q u v w) (same : SameRow Q w t) : IntrinsicSum Q u v t := by
  obtain ⟨_,_,_,_,_,_,gu,gv,xadd,yadd,gw⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr sum
  obtain ⟨_,_,gt⟩ := p.cover t
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gw gt same
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gu,gv,xadd,yadd,gt⟩

/-- Only two actual computations are needed. Existence of the
    products in the first one also forces axial coefficients. -/
theorem rows_span_axes_iff (p : Spine Q e f o) :
    (∃ u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧ IntrinsicSum Q u v w) ↔
    ∀ z, z=e ∨ z=f →
      ∃ t i j k l, Projective.pairing Q e w z t ∧ Projective.pairing Q e x z i ∧
        Projective.pairing Q e y z j ∧ Times Q e f a i k ∧ Times Q e f b j l ∧ Plus Q e f k l t := by
  constructor
  · rintro ⟨_,_,sx,sy,s⟩ z _
    obtain ⟨t,_,wz,_⟩ := pair_value p w z
    obtain ⟨i,j,k,l,xz,yz,m,n,add⟩ := (rows_span_read p sx sy s z t).mp wz
    exact ⟨t,i,j,k,l,wz,xz,yz,m,n,add⟩
  intro axes
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,ga,_⟩,⟨_,_,gb,_⟩,_⟩ := axes e (.inl rfl)
  obtain ⟨c,u,v,sx,sy,s⟩ := rows_span_build p ga.1 gb.1 x y
  refine ⟨u,v,sx,sy,rows_span_replace p s ((rows_span_two_columns p).mpr ?_)⟩
  intro z mark
  obtain ⟨t,i,j,k,l,wz,xz,yz,m,n,add⟩ := axes z mark
  exact ⟨t,(rows_span_read p sx sy s z t).mpr ⟨i,j,k,l,xz,yz,m,n,add⟩,wz⟩

/-- The universal graph detects exactly the original two
    dilations and point sum, including the axiality of the coefficients. -/
theorem rows_span_graph_iff (p : Spine Q e f o) :
    (∃ u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧ IntrinsicSum Q u v w) ↔
    ∀ z t, Projective.pairing Q e w z t ↔
      ∃ i j k l, Projective.pairing Q e x z i ∧ Projective.pairing Q e y z j ∧
        Times Q e f a i k ∧ Times Q e f b j l ∧ Plus Q e f k l t := by
  constructor
  · rintro ⟨_,_,sx,sy,s⟩
    exact rows_span_read p sx sy s
  intro test
  apply (rows_span_axes_iff p).mpr
  intro z _
  obtain ⟨t,_,wz,_⟩ := pair_value p w z
  obtain ⟨i,j,k,l,xz,yz,m,n,add⟩ := (test z t).mp wz
  exact ⟨t,i,j,k,l,wz,xz,yz,m,n,add⟩

/-- All combinations of the same two rows with the same coefficients
    give the same incidence row. -/
theorem rows_span_unique (p : Spine Q e f o)
    (left : ∃ u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧ IntrinsicSum Q u v w)
    (right : ∃ u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧ IntrinsicSum Q u v t) :
    SameRow Q w t := by
  obtain ⟨_,_,sx,sy,s⟩ := left
  obtain ⟨_,_,sx',sy',s'⟩ := right
  apply (rows_span_two_columns p).mpr
  intro z _
  obtain ⟨c,_,wz,_⟩ := pair_value p w z
  exact ⟨c,wz,(rows_span_read p sx' sy' s' z c).mpr ((rows_span_read p sx sy s z c).mp wz)⟩

/-- The two distinguished columns are exactly the coefficients of
    the row in the marked basis. This includes either zero coefficient. -/
theorem rows_span_basis (p : Spine Q e f o) :
    (∃ u v, ProjectiveScale Q e a e u ∧ ProjectiveScale Q e b f v ∧ IntrinsicSum Q u v w) ↔
    Projective.pairing Q e w e a ∧ Projective.pairing Q e w f b := by
  obtain ⟨ee,ef⟩ := SymmetryTest.frame_pairings p (p.row_zero (.inl rfl))
  obtain ⟨fe,ff⟩ := SymmetryTest.frame_pairings p (p.incidence.mark p.origin)
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,_,sx,sy,s⟩
    exact ⟨add_first p s (scale_pairing_left p sx ee (p.unit_right sx.1))
        (scale_pairing_left p sy fe (p.times_zero_right sy.1)) (op.plus_zero sx.1 p.origin),
      add_first p s (scale_pairing_left p sx ef (p.times_zero_right sx.1))
        (scale_pairing_left p sy ff (p.unit_right sy.1))
        (op.commute p.origin (op.plus_zero sy.1 p.origin))⟩
  rintro ⟨we,wf⟩
  apply (rows_span_axes_iff p).mpr
  intro z mark
  rcases mark with rfl|rfl
  · exact ⟨a,_,o,a,o,we,ee,fe,p.unit_right we.1,p.times_zero_right wf.1,op.plus_zero we.1 p.origin⟩
  exact ⟨b,o,_,o,b,wf,ef,ff,p.times_zero_right we.1,p.unit_right wf.1,
    op.commute p.origin (op.plus_zero wf.1 p.origin)⟩

/-- Every row admits exactly one pair of coefficients, specified by
    its two marked entries. The result quantifies over combinations
    without assuming a row evaluator or unique point representatives. -/
theorem rows_span_expansion (r : ReturnsAt K e f o) (w : X) :
    let Q := Links K
    ∃ a b, Radial Q e a ∧ Radial Q e b ∧
      ∀ c d, (∃ u v, ProjectiveScale Q e c e u ∧ ProjectiveScale Q e d f v ∧ IntrinsicSum Q u v w) ↔
        c=a ∧ d=b := by
  intro Q
  obtain ⟨a,ra,we,_⟩ := pair_value r.spine w e
  obtain ⟨b,rb,wf,_⟩ := pair_value r.spine w f
  refine ⟨a,b,ra,rb,fun c d => (rows_span_basis r.spine).trans ?_⟩
  constructor
  · exact fun reads => ⟨pair_unique r.spine reads.1 we,pair_unique r.spine reads.2 wf⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨we,wf⟩

#print axioms rows_span_replace
#print axioms rows_span_axes_iff
#print axioms rows_span_graph_iff
#print axioms rows_span_unique
#print axioms rows_span_basis
#print axioms rows_span_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsSpan
