import ReturnArithmeticCubic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- A contact correspondence transports the zero branch and both
    components of every paired motion, in either direction. -/
theorem un_mul (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    am_mul Q e o a b c ↔ am_mul R E O A B C := by
  constructor
  · rintro (⟨ao,co⟩|⟨H,J,m,ea,bc⟩)
    · exact .inl ⟨(ir_push_row d da do').mp ao,(ir_push_row d dc do').mp co⟩
    exact .inr ⟨_,_,rw_pair d m,⟨_,_,de,da,ea⟩,⟨_,_,db,dc,bc⟩⟩
  rintro (⟨ao,co⟩|⟨H,J,m,ea,bc⟩)
  · exact .inl ⟨(ir_push_row d da do').mpr ao,(ir_push_row d dc do').mpr co⟩
  exact .inr ⟨_,_,rw_pair d.flip m,⟨_,_,de,da,ea⟩,⟨_,_,db,dc,bc⟩⟩

/-- Covering both sets of labels lets every scalar test be checked
    in the opposite presentation. -/
theorem un_value (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ap_value Q e o a b c ↔ ap_value R E O A B C := by
  constructor
  · intro h
    refine ⟨(ir_aligned d de dc).mp h.1,?_⟩
    intro t u m
    obtain ⟨x,xt⟩ := d.right t
    obtain ⟨y,yu⟩ := d.right u
    exact (d.edge da yu).symm.trans
      ((h.2 ((un_mul d de do' xt db yu).mpr m)).trans (d.edge dc xt))
  intro h
  refine ⟨(ir_aligned d de dc).mpr h.1,?_⟩
  intro t u m
  obtain ⟨x,tx⟩ := d.left t
  obtain ⟨y,uy⟩ := d.left u
  exact (d.edge da uy).trans
    ((h.2 ((un_mul d de do' tx db uy).mp m)).trans (d.edge dc tx).symm)

theorem un_cube (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B : Y} (da : F a A) (db : F b B) :
    ac_shift Q e o a b ↔ ac_shift R E O A B := by
  constructor
  · rintro ⟨x,y,h,m,n⟩
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    exact ⟨u,v,(ir_carry_sum d de da xu).mp h,
      (un_mul d de do' xu xu yv).mp m,(un_mul d de do' xu yv db).mp n⟩
  rintro ⟨u,v,h,m,n⟩
  obtain ⟨x,xu⟩ := d.right u
  obtain ⟨y,yv⟩ := d.right v
  exact ⟨x,y,(ir_carry_sum d de da xu).mpr h,
    (un_mul d de do' xu xu yv).mpr m,(un_mul d de do' xu yv db).mpr n⟩

theorem un_recip (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B : Y} (da : F a A) (db : F b B) :
    ac_recip Q e o a b ↔ ac_recip R E O A B :=
  or_congr (and_congr (ir_push_row d da do') (ir_push_row d db do'))
    (un_mul d de do' da db de)

theorem un_compact (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ac_compact Q e o a b c ↔ ac_compact R E O A B C := by
  constructor
  · rintro ⟨x,v,h⟩
    obtain ⟨y,xy⟩ := d.left x
    exact ⟨y,(un_value d de do' da db xy).mp v,(un_cube d de do' xy dc).mp h⟩
  rintro ⟨y,v,h⟩
  obtain ⟨x,xy⟩ := d.right y
  exact ⟨x,(un_value d de do' da db xy).mpr v,(un_cube d de do' xy dc).mpr h⟩

theorem un_partner (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ac_partner Q e o a b c ↔ ac_partner R E O A B C := by
  constructor
  · rintro ⟨x,y,z,h,s,g,r⟩
    obtain ⟨i,xi⟩ := d.left x
    obtain ⟨j,yj⟩ := d.left y
    obtain ⟨k,zk⟩ := d.left z
    exact ⟨i,j,k,(un_value d de do' da db xi).mp h,(ir_carry_sum d xi yj do').mp s,
      (un_cube d de do' yj zk).mp g,(un_recip d de do' zk dc).mp r⟩
  rintro ⟨i,j,k,h,s,g,r⟩
  obtain ⟨x,xi⟩ := d.right i
  obtain ⟨y,yj⟩ := d.right j
  obtain ⟨z,zk⟩ := d.right k
  exact ⟨x,y,z,(un_value d de do' da db xi).mpr h,(ir_carry_sum d xi yj do').mpr s,
    (un_cube d de do' yj zk).mpr g,(un_recip d de do' zk dc).mpr r⟩

#print axioms un_mul
#print axioms un_value
#print axioms un_cube
#print axioms un_recip
#print axioms un_compact
#print axioms un_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
