import ReturnExposurePull
import ReturnExposureColumn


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


variable {L : X → X → X → Prop}
variable {s n g : X}

theorem ev_pull_add (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (mz : M z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w := by
  obtain ⟨t,add⟩ := sum_full p u v
  have row : SameRow Q t w := by
    intro k
    obtain ⟨j,nj⟩ := m.2 k
    obtain ⟨_,ra,xa,_⟩ := pair_value p x j
    obtain ⟨_,rb,yb,_⟩ := pair_value p y j
    obtain ⟨_,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra rb
    have tk := add_first p add ((probe_pair p (nj mx) _).mp xa) ((probe_pair p (nj my) _).mp yb) ab
    have wk := (probe_pair p (nj mz) _).mp (add_first p s xa yb ab)
    exact (pair_hit p tk).trans (pair_hit p wk).symm
  obtain ⟨_,_,_,_,_,_,gu,gv,i,j,gt⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr add
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gu,gv,i,j,pj_grid p gt row⟩

theorem ev_pull_scale (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (s : ProjectiveScale Q e a x y) :
    ProjectiveScale Q e a u v := by
  obtain ⟨t,sc⟩ := scale_full p s.1 u
  have row : SameRow Q t v := by
    intro k
    obtain ⟨j,nj⟩ := m.2 k
    obtain ⟨_,rb,xb,_⟩ := pair_value p x j
    obtain ⟨_,ab⟩ := p.product s.1 rb
    have tk := scale_pairing_left p sc ((probe_pair p (nj mx) _).mp xb) ab
    have vk := (probe_pair p (nj my) _).mp (scale_pairing_left p s xb ab)
    exact (pair_hit p tk).trans (pair_hit p vk).symm
  obtain ⟨r,D,z,d,de,du,zt⟩ := sc
  exact ⟨r,D,z,d,de,du,fun i => (zt i).trans (row i)⟩

theorem ev_pull_step (p : Spine Q e f o) (m : ev_pull Q M) (mx : M x u)
    (my : M y v) (mz : M z w) (s : ev_step Q x y z) : ev_step Q u v w := by
  obtain ⟨a,t,sc,sm⟩ := (ev_column p).mp s
  obtain ⟨b,mb⟩ := m.1 t
  exact (ev_column p).mpr ⟨_,_,ev_pull_scale p m my mb sc,ev_pull_add p m mx mb mz sm⟩

theorem ev_pull_row (m : ev_pull Q M) (mu : M x u) (mv : M x v) : SameRow Q u v := by
  intro k
  obtain ⟨j,r⟩ := m.2 k
  exact (identity_probe _ _).symm.trans (((r mu Eq (identity_dilation Q)).symm.trans
    (r mv Eq (identity_dilation Q))).trans (identity_probe _ _))

/-- All observable substitutions preserve equivalence of ordered pairs.
    The images of a point need only agree as rows. -/
theorem ev_natural (p : Spine Q e f o) (m : ev_pull Q M) (r : ev_link Q x y u v)
    (xa : M x a) (yb : M y b) (uc : M u c) (vd : M v d) : ev_link Q a b c d := by
  intro S h t
  let A := fun x y => ∃ a b, M x a ∧ M y b ∧ S a b
  have act : ev_test Q A := by
    refine ⟨?_,?_,?_⟩
    · rintro i j k st ⟨l,n,il,jn,g⟩
      obtain ⟨w,kw⟩ := m.1 k
      exact ⟨_,_,kw,jn,h.1 l n w (ev_pull_step p m il jn kw st) g⟩
    · rintro i j k st ⟨l,n,il,jn,g⟩
      obtain ⟨w,kw⟩ := m.1 k
      exact ⟨_,_,il,kw,h.2.1 l n w (ev_pull_step p m jn il kw st) g⟩
    rintro i j ⟨l,n,il,in',g⟩
    obtain ⟨w,jw⟩ := m.1 j
    have same : ev_step Q n l l := fun _ _ t _ => ev_pull_row m in' il t
    exact ⟨_,_,jw,jw,h.2.2 _ _ (h.2.1 l n l same g)⟩
  obtain ⟨i,j,ui,vj,s⟩ := r A act ⟨_,_,xa,yb,t⟩
  exact h.2.1 c j d (fun _ _ t _ => ev_pull_row m vj vd t)
    (h.1 i j c (fun _ _ t _ => ev_pull_row m ui uc t) s)

#print axioms ev_pull_add
#print axioms ev_pull_scale
#print axioms ev_pull_step
#print axioms ev_pull_row
#print axioms ev_natural
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
