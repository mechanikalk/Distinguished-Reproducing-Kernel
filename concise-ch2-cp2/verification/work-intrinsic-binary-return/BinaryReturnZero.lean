import BinaryReturnColumn
import BinaryReturnCancel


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

local notation "L" => Links K

/-- Conjugate a displacement by the linked scaling. Its target
    can be represented by any name for the required incidence row. -/
theorem br_pull (q : br_weak K e f o)
    (m : LinkedPair K M N) (vu : M v u) (row : SameRow L u y)
    (nk : ¬ Origin L k) (d : AlongPencil L k D) (oy : D o y) :
    PencilColumn L o v v o := by
  let P := fun a b => ∃ i j t, M a i ∧ D i j ∧ M b t ∧ SameRow L t j
  have pm := m.parallel
  have along : AlongPencil L k P := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a
      obtain ⟨i,ai⟩ := pm.total a
      obtain ⟨j,ij⟩ := d.total i
      obtain ⟨b,bj⟩ := pm.onto j
      exact ⟨b,i,j,j,ai,ij,bj,fun _ => Iff.rfl⟩
    · rintro a x z b c na same ⟨i,j,t,xi,ij,bt,tj⟩ ⟨l,r,w,zl,lr,cw,wr⟩
      apply (pm.compare na bt cw).mpr
      have good := d.keep na ((pm.compare na xi zl).mp same) ij lr
      exact fun x rx => (tj x).trans ((good x rx).trans (wr x).symm)
    rintro x b ⟨i,j,t,xi,ij,bt,tj⟩
    apply (pm.compare nk xi bt).mpr
    exact fun a ra => (d.stays ij a ra).trans (tj a).symm
  exact br_clear q nk along ⟨o,y,u,m.fixes q.2.2.1 (br_zero q),oy,vu,row⟩

/-- Use the clock's first panel and its own shift at the higher
    level to build the operation at the unit level. -/
theorem br_vertical (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h) (stop : br_stop L e f o t)
    (path : PencilTrack L e f o a h z t) :
    ∃ v, Grid L e f o e v ∧ PencilColumn L o v v o := by
  have ne := br_start q g miss tick stop path
  obtain ⟨_,x,y,u,v,gx,gy,_,gv,move⟩ := br_first path ne.1
  obtain ⟨k,D,nk,d,oy⟩ := br_displace q gx gy gv move ne.2.1
  obtain ⟨M,N,m,eh⟩ := (q.2.1 _ ⟨h,gy.2.1,fun _ => Iff.rfl⟩).resolve_left ne.2.2
  obtain ⟨u',vu⟩ := m.1.1 v
  exact ⟨v,gv,br_pull q m vu (br_rescale q gy gv m eh vu) nk d oy⟩

/-- Enter the diagonal at (a,a), leave it at (v,v), then cancel its first column. -/
theorem br_zero_path (q : br_weak K e f o) (cv : PencilColumn L o v v o) (a : X) :
    PencilPath L o a o o v := by
  have idp : AlongPencil L e Eq := by
    exact ⟨⟨fun _ => ⟨_,rfl⟩,by rintro _ _ _ _ _ _ same rfl rfl; exact same⟩,
      by rintro _ _ rfl; exact ident⟩
  have hit : PencilColumn L o o a a :=
    ⟨a,.inr ⟨Eq,unchanged L,rfl,rfl⟩,e,Eq,q.2.2.2.1,idp,rfl,rfl⟩
  intro S st start
  exact st.1 v v o cv (st.2.2 a v (st.2.1 a o a hit start))

theorem br_track (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h) (stop : br_stop L e f o t)
    (path : PencilTrack L e f o a h z t) : PencilTrack L e f o o h o t := by
  obtain ⟨v,gv,cv⟩ := br_vertical q g miss tick stop path
  obtain ⟨_,sl,oe⟩ := q.1.2.2
  obtain ⟨c,_,corner,_⟩ := gv.2.2.2
  have ro := zero_axis (e:=e) q.2.2.1
  have zero : Grid L e f o o o := ⟨ro,ro,ident,c,o,corner,zero_axis q.2.2.1,ident,ident⟩
  have one : Grid L e f e o e := ⟨.inl rfl,ro,ident,c,o,corner,zero_axis q.2.2.1,ident,
    flip (sl.along oe)⟩
  have panel (x : X) (gx : Grid L e f x o x) : PencilPanel L e f o x o o e :=
    ⟨x,o,o,v,gx,zero,zero,gv,br_zero_path q cv x⟩
  intro P init step
  have done := path (fun _ y => y=e ∨ P o y) (.inl rfl) (by
    rintro _ y _ j (eq|prev) _ b
    · subst y
      exact .inr (step e e o j init (panel e one) b)
    exact .inr (step o y o j prev (panel o zero) b))
  exact done.resolve_left (br_start q g miss tick stop path).1

#print axioms br_pull
#print axioms br_vertical
#print axioms br_zero_path
#print axioms br_track
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
