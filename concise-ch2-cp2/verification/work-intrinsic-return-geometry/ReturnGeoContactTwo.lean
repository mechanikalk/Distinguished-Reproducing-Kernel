import ReturnGeoContact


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
/-- In the putative stationary case with a reference loop, the quiet
    rows have at most two values. The shift transports this bound
    to the neighbors of e. Only the single quiet name o is used. -/
theorem ge_contact_two (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ f t, Q f f ∧ ¬ Q f e ∧ Q t e ∧ Q t f ∧
      ∀ z, Q z e → SameRow Q t z ∨ z=e := by
  have ne := rb_shift_live sym sh
  have ro := (ge_contact_exception sym neq sh loc turn off).1
  have miss := ro.resolve_left neq
  have no := off o ro
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases rb_shift_partner ne loc r with eq|⟨_,_,p,ex⟩
    · exact .inr eq
    exact .inl (r.resolve_right fun dis => dis ⟨e,ee,(fixed _ _ p _ ex e).mp ee⟩).symm
  have spin (x : X) : ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) := by
    obtain ⟨y,D,d,xy,ey⟩ := turn x
    exact ⟨D,y,⟨d.1,d.2.1,d.2.2.1⟩,xy,axis y (rb_shift_aligned ne neq loc ey)⟩
  rcases loc e e (.inl rfl) (.inl rfl) with eq|eq|⟨_,_,_,_,S,_,_,_,_,_,w,hit,ret⟩
  · exact (neq eq).elim
  · exact (neq eq).elim
  obtain ⟨_,run,_⟩ := rb_trace w
  have r := sc_layer run
  obtain ⟨u,qu⟩ := r (fun A => A e → ∃ y, sx_quiet Q y e) (fun q => ⟨e,q⟩)
    (fun _ _ ⟨y,_,_,q⟩ => ⟨y,q⟩) hit
  obtain ⟨_,b,d,ub,p⟩ := spin u
  obtain ⟨f,ef⟩ := d.left e
  have ff := (d.edge ef ef).mp ee
  have q : sx_quiet Q e f := by
    have bf := rr_quiet d ub ef qu
    rcases p with eq|eq
    · exact eq ▸ bf
    subst b
    intro t rt
    rcases axis t rt with eq|eq
    · subst t
      exact bf e (.inr fun ⟨k,ok,ek⟩ => miss ⟨k,ek,ok⟩)
    subst t
    exact bf o (.inl rfl)
  have orbit (x : X) (xx : Q x x) : ∃ D, Bridge Q Q D ∧ D e x := by
    obtain ⟨_,b,s,xb,dich⟩ := spin x
    have eq := dich.resolve_right fun eq => no (eq ▸ (s.edge xb xb).mp xx)
    subst b
    exact ⟨_,s.flip,xb⟩
  have k := r (fun A => (∃ x, Q x x ∧ A x) ∧
    ∃ y, Q y y ∧ ∀ z, sx_quiet Q y z → A z)
    ⟨⟨f,ff,q⟩,e,ee,fun _ hz => hz⟩ (by
      rintro A ⟨⟨x,xx,ax⟩,_⟩
      have step (z : X) (xz : sx_quiet Q x z) : sx_next Q A z :=
        ⟨x,fun n => n _ xx,ax,xz⟩
      obtain ⟨_,s,ex⟩ := orbit x xx
      obtain ⟨z,fz⟩ := s.left f
      exact ⟨⟨z,(s.edge fz fz).mp ff,step z (rr_quiet s ex fz q)⟩,x,xx,step⟩)
  obtain ⟨y,yy,endp⟩ := k.2
  obtain ⟨_,s,ey⟩ := orbit y yy
  obtain ⟨v,fv⟩ := s.left f
  obtain ⟨c,oc⟩ := s.left o
  have bound (z : X) (qz : sx_quiet Q y z) := axis z (ret _ (endp z qz))
  have ve := (bound v (rr_quiet s ey fv q)).resolve_right fun eq =>
    no (eq ▸ (s.edge fv fv).mp ff)
  have co := (bound c (rr_quiet s ey oc off)).resolve_left fun eq =>
    no ((s.edge oc oc).mpr (eq.symm ▸ ee))
  subst v
  subst c
  obtain ⟨_,_,m,_,_,oe,one⟩ := sh
  obtain ⟨t,ft⟩ := m.total f
  have same : Same Q e o f :=
    fun x rx => ⟨fun a => (off x rx a).elim,fun a => (q x rx a).elim⟩
  have te := ((m.compare ne oe ft).mp same e (.inl rfl)).mp ee
  have tf := (rb_shift_row sym m (one f q) ft).mp ff
  refine ⟨f,t,ff,q e (.inl rfl),te,tf,?_⟩
  intro z ze
  obtain ⟨a,az⟩ := m.onto z
  have oa := (m.compare ne oe az).mpr (rb_shift_meet sym ee ze)
  have qa : sx_quiet Q e a := fun j rj v => off j rj ((oa j rj).mpr v)
  obtain ⟨l,al⟩ := s.left a
  rcases bound _ (rr_quiet s ey al qa) with p|p
  · subst l
    exact .inl (dc_parallel_row sym m ft az (s.flip.same_row fv al))
  subst l
  have pin := ((rb_target ne loc (.inl rfl)).resolve_left neq).2
  exact .inr (pin z (dc_parallel_row sym m oe az (s.flip.same_row oc al)))

#print axioms ge_contact_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
