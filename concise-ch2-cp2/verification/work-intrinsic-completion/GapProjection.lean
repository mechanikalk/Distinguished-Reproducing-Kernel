import CentreEntry

/- A single axial point is to reproduce both the squared length of a
   pair of fixed readings and its first projection. The quarter turn
   appears in the proof when those readings are the origin and unit. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K A : X → X → X → Prop}
variable {e f o : X}

/-- Reproduce a prescribed projection and squared length simultaneously.
    The norm belongs to the same scalar that realizes the half trace. -/
theorem roots_projection (s : OrbitSource K e f o) :
    CentreRoots K ↔
    let Q := Links K
    ∀ a b n, Adjoint Q e f a a → Adjoint Q e f b b → CartesianNorm Q e f a b n →
      ∃ x y, HalfTrace Q e f x a ∧ Adjoint Q e f x y ∧ Times Q e f x y n := by
  have d := s.diagonal.tests
  have h := d.1.geometry
  have p := h.spine
  apply (centre_roots_iff s).trans
  constructor
  · intro t _ a b n ha hb norm
    obtain ⟨i,_,turn,_⟩ := t.2.2
    have phase := (phase_image_iff p h.anchor).mp turn
    have c : Abelian (Links K) e f := dilation_order p h.anchor d.2
    have ri : Radial (Links K) e i := by
      obtain ⟨_,adj,_⟩ := phase
      exact adj.radial
    obtain ⟨x,point,_⟩ := cartesian_point p ri ha hb
    obtain ⟨y,xy,prod⟩ := point.norm p c phase norm
    exact ⟨x,y,point.trace p c phase,xy,prod⟩
  intro lift
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have re : Radial (Links K) e e := .inl rfl
  have test : CartesianNorm (Links K) e f o e e :=
    ⟨o,e,p.times_zero_left ro,p.unit_left re,ops.commute p.origin (ops.plus_zero re p.origin)⟩
  obtain ⟨x,y,⟨z,t,ax,total,doubled⟩,ay,prod⟩ :=
    lift o e e (adjoint_zero p) (adjoint_unit p) test
  obtain rfl := adjoint_unique p ax ay
  obtain rfl := ops.single p.origin doubled (ops.plus_zero ro p.origin)
  exact phase_tests_iff.mpr ⟨d,x,phase_generator p h.anchor ⟨_,ax,prod,total⟩⟩

/-- The fixed inputs can instead be recognized by uniqueness of their
    two readings on the unit ray, for either compact measurement. -/
theorem roots_solo_projection (s : OrbitSource K e f o) (g : RowGraph (Links K) e f o A) :
    CentreRoots K ↔
    let Q := Links K
    ∀ a b n, Solo A Q e o a → Solo A Q e o b → CartesianNorm Q e f a b n →
      ∃ x y, HalfTrace Q e f x a ∧ Adjoint Q e f x y ∧ Times Q e f x y n := by
  have d := s.diagonal.tests
  have h := d.1.geometry
  have read := solo_iff h g (dilation_order h.spine h.anchor d.2)
  apply (roots_projection s).trans
  exact ⟨fun k a b n u v => k a b n ((read a).mp u) ((read b).mp v),
    fun k a b n u v => k a b n ((read a).mpr u) ((read b).mpr v)⟩

/-- If x is opposite y, the displacement from y to a is a+x. -/
theorem projection_displacement {Q : X → X → Prop} {x y a v : X} (p : Spine Q e f o)
    (neg : Plus Q e f y x o) (add : Plus Q e f a x v) : IntrinsicSum Q y v a := by
  have ops := Seed.moves p.incidence p.moves
  have read := p.incidence.projective_plus p.moves
  have ry := ((read _ _ _).mpr neg).1
  have ra := ((read _ _ _).mpr add).1
  obtain ⟨_,yv⟩ := ops.sum_exists p.origin ry add.1
  have eq := p.plus_assoc neg (ops.commute p.origin add)
    (ops.commute p.origin (ops.plus_zero ra p.origin)) yv
  exact ((read _ _ _).mpr (eq.symm ▸ yv : Plus Q e f y v a)).2.2.2

/-- From a single compact measurement graph, every fixed scalar b has
    an axial representative y whose squared distance from each fixed a
    is the sum of their squared distances from the origin. No mark or
    coordinate system is supplied on the right. -/
theorem roots_side_profile (s : OrbitSource K e f o) (g : RowGraph (Links K) e f o A) :
    CentreRoots K ↔
    ∀ z b, TableCentre A z → DrawReal A b → ∃ y r,
      DrawValues A y ∧ TableSide A z b r ∧
      ∀ a, DrawReal A a → ∃ t n, TableSide A z a t ∧
        DrawRead A DrawAdd t r n ∧ TableSide A y a n := by
  have d := s.diagonal.tests
  have h := d.1.geometry
  have p := h.spine
  have c : Abelian (Links K) e f := dilation_order p h.anchor d.2
  have m := (pencil_measure p).mpr ((projection_table p h.anchor c).mpr
    ((shear_graph p h.anchor c).mpr g))
  have add (u v w : X) := ((matches_drawings d m).add u v w).trans
    ((measured_iff.mpr d).arithmetic.plus u v w)
  have center := (pencil_detect d m).zero
  have base (u n : X) := (table_side d m o u n).trans
    (side_read p ((sum_laws p).reversible.zero p.origin u).1)
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have re : Radial (Links K) e e := .inl rfl
  constructor
  · intro roots z b hz hb
    obtain rfl := (center z).mp hz
    have fixed := (norm_draw_real d m b).mp hb
    obtain ⟨i,_,turn,_⟩ := ((centre_roots_iff s).mp roots).2.2
    have ph := (phase_image_iff p h.anchor).mp turn
    have ri : Radial (Links K) e i := by
      obtain ⟨_,adj,_⟩ := ph
      exact adj.radial
    obtain ⟨x,ib⟩ := p.product ri fixed.radial
    have rx := PencilMoves.product_axis ib
    obtain ⟨y,xy⟩ := ops.solve p.origin rx ro
    have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.1
    obtain ⟨r,bb⟩ := p.product fixed.radial fixed.radial
    refine ⟨y,r,(draw_axis d m y).mpr ry,(base b r).mpr (line_pair p fixed.radial fixed bb),?_⟩
    intro a ha
    have real := (norm_draw_real d m a).mp ha
    obtain ⟨v,ax⟩ := ops.sum_exists p.origin real.radial rx
    have cart : Cartesian (Links K) e f i v a b := ⟨real,fixed,x,ib,ax⟩
    obtain ⟨t,aa⟩ := p.product real.radial real.radial
    obtain ⟨n,total⟩ := ops.sum_exists p.origin (PencilMoves.product_axis aa)
      (PencilMoves.product_axis bb)
    obtain ⟨_,adj,prod⟩ := cart.norm p c ph ⟨t,r,aa,bb,total⟩
    exact ⟨t,n,(base a t).mpr (line_pair p real.radial real aa),(add t r n).mpr total,
      (table_side d m y a n).mpr ⟨v,projection_displacement p (ops.commute p.origin xy) ax,
        line_pair p ax.1 adj prod⟩⟩
  intro profile
  have one := (norm_draw_real d m e).mpr (adjoint_unit p)
  obtain ⟨y,r,hy,er,all⟩ := profile o e ((center o).mpr rfl) one
  obtain rfl := pair_unique p (p.unit_pair re) ((base e r).mp er)
  obtain ⟨x,yx⟩ := ops.solve p.origin ((draw_axis d m y).mp hy) ro
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr yx).2.1
  obtain ⟨t,n,ot,tn,yn⟩ := all o ((norm_draw_real d m o).mpr (adjoint_zero p))
  obtain rfl := pair_unique p (pair_zero_left p o) ((base o t).mp ot)
  obtain rfl := ops.single p.origin (ops.commute p.origin (ops.plus_zero re p.origin))
    ((add o e n).mp tn)
  have xnorm := (side_read p ((p.incidence.projective_plus p.moves _ _ _).mpr yx).2.2.2).mp
    ((table_side d m y o e).mp yn)
  obtain ⟨u,adj⟩ := adjoint_exists p rx
  obtain ⟨_,xu⟩ := p.product rx adj.1
  obtain rfl := pair_unique p xnorm (line_pair p rx adj xu)
  obtain ⟨t,w,et,tw,yw⟩ := all e one
  obtain rfl := pair_unique p (p.unit_pair re) ((base e t).mp et)
  obtain ⟨v,ex⟩ := ops.sum_exists p.origin re rx
  obtain ⟨_,eu⟩ := ops.sum_exists p.origin re adj.1
  obtain ⟨_,prod⟩ := p.product ex.1 eu.1
  have av := (adjoint_unit p).add p adj ex eu
  have vn := (side_read p (projection_displacement p yx ex)).mp ((table_side d m y e w).mp yw)
  obtain rfl := pair_unique p vn (line_pair p ex.1 av prod)
  obtain ⟨_,trace⟩ := ops.sum_exists p.origin rx adj.1
  obtain ⟨_,shift⟩ := ops.sum_exists p.origin re trace.1
  have expanded := gap_expand p ex eu prod trace shift xu
  have eq := ops.cancel p.origin (ops.commute p.origin expanded) ((add e e w).mp tw)
  have zero := ops.cancel p.origin (eq ▸ shift) (ops.plus_zero re p.origin)
  exact (centre_roots_iff s).mpr
    (phase_tests_iff.mpr ⟨d,x,phase_generator p h.anchor ⟨u,adj,xu,zero ▸ trace⟩⟩)

#print axioms projection_displacement
#print axioms roots_side_profile
#print axioms roots_projection
#print axioms roots_solo_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
