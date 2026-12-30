import RHComplement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- The pencil is specified by four incidence conditions. No bracket
    conjugation, common scalar or specified lift occurs in the definition. -/
def PencilCross (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (E A B C F : X × X × X) (x y z t s : X) : Prop :=
  ∃ U V Y Z, PencilMember Q e o f sign E A x U ∧ PencilMember Q e o f sign E B y V ∧
    PencilMember Q e o f sign E C z Y ∧ PencilMember Q e o f sign E F t Z ∧
    LineCross Q e o (hp_det Q e o) E U V Y Z s

theorem pencil_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (he : hp_axes Q e E)
    (au : PencilMember Q e o f sign E A x U) (bv : PencilMember Q e o f sign E B y V)
    (cy : PencilMember Q e o f sign E C z Y) (fz : PencilMember Q e o f sign E F t Z) :
    PencilCross Q e o f sign E A B C F x y z t s ↔ LineCross Q e o (hp_det Q e o) E U V Y Z s := by
  refine ⟨?_,fun h => ⟨U,V,Y,Z,au,bv,cy,fz,h⟩⟩
  rintro ⟨_,_,_,_,a,b,c,d,h⟩
  exact (cross_lifts w pin he a.1 b.1 c.1 d.1 au.1 bv.1 cy.1 fz.1
    (member_join w a au) (member_join w b bv) (member_join w c cy) (member_join w d fz)).mp h

theorem cross_complements (w : rw_marked Q e o f M D P)
    (aa : hp_polar Q e o f sign E p A x U u) (bb : hp_polar Q e o f sign E p B y V v)
    (cc : hp_polar Q e o f sign E p C z Y i) (ff : hp_polar Q e o f sign E p F t Z j)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) (pb : hs_pair Q e o sign E.1 p B.1 y o)
    (rs : am_star Q e o r s) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o (hp_det Q e o) E U V Y Z s := by
  obtain ⟨a,ca⟩ := hp_det_total w aa.1.1 cc.2.1.1 aa.2.1.1
  obtain ⟨b,fb⟩ := hp_det_total w aa.1.1 ff.2.1.1 bb.2.1.1
  obtain ⟨c,cb⟩ := hp_det_total w aa.1.1 cc.2.1.1 bb.2.1.1
  obtain ⟨g,fa⟩ := hp_det_total w aa.1.1 ff.2.1.1 aa.2.1.1
  obtain ⟨a',ra,sa,_⟩ := am_star_total w (hp_det_axis w ca)
  obtain ⟨b',_,sb,_⟩ := am_star_total w (hp_det_axis w fb)
  obtain ⟨c',rc,sc,_⟩ := am_star_total w (hp_det_axis w cb)
  obtain ⟨g',_,sg,_⟩ := am_star_total w (hp_det_axis w fa)
  have rd := hs_axis w pp
  obtain ⟨_,da,_⟩ := am_total w rd a'
  obtain ⟨_,db,_⟩ := am_total w rd b'
  obtain ⟨_,dc,_⟩ := am_total w rd c'
  obtain ⟨_,dg,_⟩ := am_total w rd g'
  obtain ⟨_,dd,_⟩ := am_total w rd d
  have star : CrossFraction Q e o a b c g r ↔ CrossFraction Q e o a' b' c' g' s :=
    ⟨fraction_star w sa sb sc sg rs, fraction_star w (am_star_rev w sa) (am_star_rev w sb)
      (am_star_rev w sc) (am_star_rev w sg) (am_star_rev w rs)⟩
  have out := cross_at (r:=s) w (det_volume w)
    (complement_bracket w cc aa pp pa ca sa da) (complement_bracket w ff bb pp pb fb sb db)
    (complement_bracket w cc bb pp pb cb sc dc) (complement_bracket w ff aa pp pa fa sg dg)
  exact (cross_at w (det_volume w) ca fb cb fa).trans
    (star.trans ((fraction_scale w dd dd (aq_live w dd nd nd) da db dc dg ra rc).trans out.symm))

/-- Polarity carries the full domain and conjugates the value. The
    nonzero diagonal belongs to E alone. All four lifts are constructed. -/
theorem pencil_conjugate (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ep : hp_coords Q e o f E p) (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (cz : hp_coords Q e o f C z) (ft : hp_coords Q e o f F t)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) (pb : hs_pair Q e o sign E.1 p B.1 y o)
    (pc : hs_pair Q e o sign E.1 p C.1 z o) (pf : hs_pair Q e o sign E.1 p F.1 t o)
    (rs : am_star Q e o r s) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ PencilCross Q e o f sign E A B C F x y z t s := by
  obtain ⟨_,_,aa⟩ := hp_polar_total w sign ep ax
  obtain ⟨_,_,bb⟩ := hp_polar_total w sign ep by'
  obtain ⟨_,_,cc⟩ := hp_polar_total w sign ep cz
  obtain ⟨_,_,ff⟩ := hp_polar_total w sign ep ft
  exact (cross_complements w aa bb cc ff pp nd pa pb rs).trans (pencil_at w pin ep.1
    (complement_member w pin aa pp nd pa) (complement_member w pin bb pp nd pb)
    (complement_member w pin cc pp nd pc) (complement_member w pin ff pp nd pf)).symm

#print axioms PencilCross
#print axioms pencil_at
#print axioms cross_complements
#print axioms pencil_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
