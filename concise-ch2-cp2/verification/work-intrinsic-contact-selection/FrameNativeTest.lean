import FrameNativeTriangle

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Radiality only needs the zero entries of the compact table. -/
theorem signed_raw_alignment (law : ReturnsAt K e f o)
    (rad : Radial (fun a b => K a b o) x u) : Aligned (Links K) x u := by
  refine ⟨u,?_,fun _ => Iff.rfl⟩
  rcases rad with h|no
  · exact .inl h
  exact .inr fun ⟨z,xz,uz⟩ => no ⟨z,(compact_link law).mpr xz,(compact_link law).mpr uz⟩

/-- For a phase image every active input and its image are live,
    have disjoint zero sets, satisfy the nested comparison and agree
    on the old diagonal. -/
theorem signed_phase_read (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (ph : PhaseImage (Links K) e i) (sc : ProjectiveScale (Links K) e i x u) :
    let L := Dual (Links K) e false
    (x ≠ o ∧ u ≠ o ∧ Radial (fun a b => K a b o) x u ∧
      ∃ a b, K u x a ∧ L u x b ∧ L a b o) ∧ ∃ d, K x x d ∧ K u u d := by
  intro L
  obtain ⟨gap,a,b,d,pos,neg,hit,old,kept⟩ := (signed_cell_iff law nx).mpr ⟨i,ph,sc⟩
  have nu : ¬ Origin (Links K) u := fun z => nx ((Temperature.ball_compact_unit law old).mp
    ((Temperature.ball_compact_unit law kept).mpr z))
  exact ⟨⟨fun h => nx (h.symm ▸ law.spine.origin),fun h => nu (h.symm ▸ law.spine.origin),
    .inr gap,a,b,pos,neg,hit⟩,d,old,kept⟩

/-- One triangle of old zeros suffices. Only the first vertex
    needs a pole test. The other two images only have to be radial.
    The returned phase then works on every triangle through x. -/
theorem signed_one_triangle (law : ReturnsAt K e f o)
    (xy : K x y o) (xz : K x z o) (yz : K y z o)
    (xu : Radial (fun a b => K a b o) x u)
    (pos : K u x a) (neg : Dual (Links K) e false u x b)
    (hit : Dual (Links K) e false a b o) :
    (∃ v w, Radial (fun a b => K a b o) y v ∧ Radial (fun a b => K a b o) z w ∧
      K u v o ∧ K u w o ∧ K v w o) ↔
    ∃ i, PhaseImage (Links K) e i ∧ ProjectiveScale (Links K) e i x u := by
  have xyl := (compact_link law).mp xy
  have xzl := (compact_link law).mp xz
  have yzl := (compact_link law).mp yz
  have nx : ¬ Origin (Links K) x := fun h => h _ xyl
  constructor
  · rintro ⟨v,w,yv,zw,uv,uw,vw⟩
    obtain ⟨d,_,old,_⟩ := Release.rises law x
    have diag := signed_triangle_diagonal law xyl xzl yzl
      ((compact_link law).mp uv) ((compact_link law).mp uw) ((compact_link law).mp vw)
      (signed_raw_alignment law xu) (signed_raw_alignment law yv) (signed_raw_alignment law zw) old
    exact (signed_cell_iff law nx).mp ⟨xu.resolve_left (signed_different law nx pos neg hit),
      a,b,d,pos,neg,hit,old,diag⟩
  rintro ⟨i,ph,sx⟩
  obtain ⟨total,move,_⟩ := (Cycle.phase_operator_iff law).mp ph
  obtain ⟨v,sy⟩ := total y
  obtain ⟨w,sz⟩ := total z
  have ny : ¬ Origin (Links K) y := fun h => h _ yzl
  have nz : ¬ Origin (Links K) z := fun h => h _ (law.spine.symmetric xzl)
  exact ⟨v,w,(signed_phase_read law ny ph sy).1.2.2.1,(signed_phase_read law nz ph sz).1.2.2.1,
    (move _ _ _ _ _ sx sy).mp xy,(move _ _ _ _ _ sx sz).mp xz,(move _ _ _ _ _ sy sz).mp yz⟩

/-- Existence of a phase can be tested with the compact and
    negative comparisons at an arbitrary chosen nonzero point.
    The same three images must be used throughout the triangle. -/
theorem signed_triangle_roots (law : ReturnsAt K e f o) (nx : x ≠ o) :
    (let R := Radial (fun a b => K a b o)
     let L := Dual (Links K) e false
     ∃ y z u v w a b, K x y o ∧ K x z o ∧ K y z o ∧ K u v o ∧ K u w o ∧ K v w o ∧
       R x u ∧ R y v ∧ R z w ∧ K u x a ∧ L u x b ∧ L a b o) ↔ CentreRoots K := by
  obtain ⟨p,anc,_⟩ := geometry law
  have live : ¬ Origin (Links K) x := fun h => nx (p.pin h)
  refine Iff.trans ?_ (Cycle.roots law)
  constructor
  · rintro ⟨y,z,u,v,w,a,b,xy,xz,yz,uv,uw,vw,xu,yv,zw,pos,neg,hit⟩
    obtain ⟨i,ph,_⟩ := (signed_one_triangle law xy xz yz xu pos neg hit).mp
      ⟨v,w,yv,zw,uv,uw,vw⟩
    exact ⟨i,(Cycle.phase_iff law).mpr ph⟩
  rintro ⟨i,j,h⟩
  have ph := (Cycle.phase_iff law).mp ⟨j,h⟩
  obtain ⟨u,sx⟩ := ((Cycle.phase_operator_iff law).mp ph).1 x
  obtain ⟨⟨_,_,xu,a,b,pos,neg,hit⟩,_⟩ := signed_phase_read law live ph sx
  obtain ⟨y,z,xyl,xzl,yzl⟩ := signed_old_triangle p anc live
  have xy := (compact_link law).mpr xyl
  have xz := (compact_link law).mpr xzl
  have yz := (compact_link law).mpr yzl
  obtain ⟨v,w,yv,zw,uv,uw,vw⟩ := (signed_one_triangle law xy xz yz xu pos neg hit).mpr ⟨i,ph,sx⟩
  exact ⟨y,z,u,v,w,a,b,xy,xz,yz,uv,uw,vw,xu,yv,zw,pos,neg,hit⟩

#print axioms signed_raw_alignment
#print axioms signed_phase_read
#print axioms signed_one_triangle
#print axioms signed_triangle_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
