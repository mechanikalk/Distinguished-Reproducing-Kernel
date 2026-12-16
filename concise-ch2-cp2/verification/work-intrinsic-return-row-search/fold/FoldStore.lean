import FoldOrthogonal
import ClosureStore
import NativePairedActionsRelabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o a b t v y : X}
variable {K : X → X → X → Prop} {S T : X → Prop}

/-- A paired motion supplies an actual dilation probe. Choose radial
    representatives by allowing every representative with the same row. -/
theorem hs_store_probe (sym : ∀ x y, Q x y → Q y x) {M N : X → X → Prop}
    (p : sc_pair Q M N) (bt : M b t) (hit : Q a t) :
    ∃ D, Dilation Q D ∧ ProbeHit Q D a b := by
  let D (x u : X) := Radial Q x u ∧ ∃ z, M x z ∧ SameRow Q z u
  have dil : Dilation Q D := by
    refine ⟨?_,fun m => m.1,?_⟩
    · intro x
      obtain ⟨z,xz⟩ := p.1.1 x
      obtain ⟨u,xu,uz⟩ := p.1.aligned xz
      exact ⟨u,xu,z,xz,am_rev uz⟩
    intro k x w u h _ same xu wh r kr
    obtain ⟨_,i,xi,iu⟩ := xu
    obtain ⟨_,j,wj,jh⟩ := wh
    obtain ⟨q,qr⟩ := p.2.1.2.1 r
    have kq := (p.2.1.2.2 qr k).mpr (rw_align kr)
    have eq := (rw_same sym).mpr same q (rw_line.mpr kq)
    exact (iu r).symm.trans ((p.2.2 xi qr).symm.trans
      (eq.trans ((p.2.2 wj qr).trans (jh r))))
  obtain ⟨u,bu,ut⟩ := p.1.aligned bt
  exact ⟨D,dil,u,⟨bu,t,bt,am_rev ut⟩,(rw_column sym ut).mpr hit⟩

/-- A pair with all the readings of a blank input has a blank
    component, unless it already supplies a transverse point. -/
theorem hs_store_silent (s : hs_exact_local Q e o) (same : SameProbes Q o v a b) :
    (¬ Aligned Q e a ∨ ¬ Aligned Q e b) ∨ a=o ∨ b=o := by
  obtain ⟨pin,off,access,_,_⟩ := hs_exact_local_base s
  rcases hs_exact_local_decide s a with ea|miss
  · rcases hs_exact_local_decide s b with eb|miss
    · rcases hs_local_probe s ea with ao|⟨u,eu,hit,_⟩
      · exact .inr (.inl ao)
      rcases access eb with row|⟨H,J,h,eh⟩
      · exact .inr (.inr ((pin b).mp (hs_axis_zero (Q := Q) (o := b)
          (fun t q => s.2.1 t ((row t).mpr q)))))
      obtain ⟨A,B,p,ep⟩ := (access eu).resolve_left
        (fun row => s.2.1 a ((row a).mpr (s.1 _ _ hit)))
      have back := rb_shift_back (rw_motion_reflect s.1 access off h)
      have pair := rw_motion_reflect s.1 access off (pmv_join (pmv_of back) p)
      obtain ⟨D,dil,probe⟩ := hs_store_probe s.1 pair (b := b) ⟨e,eh,ep⟩ hit
      obtain ⟨z,_,oz⟩ := (same D dil).mpr probe
      exact (s.2.1 z oz).elim
    exact .inl (.inr miss)
  exact .inl (.inl miss)


/-- On the reference line two inputs sharing any probe coincide. -/
theorem hs_store_on_line (s : hs_exact_local Q e o)
    (ea : Aligned Q e a) (eb : Aligned Q e b) (at' : Q a t) (bt : Q b t) : a=b := by
  obtain ⟨_,_,p,pa⟩ := ((hs_exact_local_base s).2.2.1 ea).resolve_left
    (fun row => s.2.1 t ((row t).mpr at'))
  have ba := (p.1.2.2 pa b).mp (total_aligned_flip eb)
  obtain ⟨_,zero,_,_,root,swap,_⟩ := s
  have pin : DistinctAxis Q e := (hs_exact_exchange_joint zero root swap).1
  exact pin (rw_exact pin eb) (am_rev (ge_touch ba bt at'))

/-- Two different rows whose returned answers reproduce the readings of
    blank pairs require an actual off-line point among those six names. -/
theorem hs_store_two (s : hs_exact_local Q e o) (d : Equivalent Q (Links K))
    (row : ConstantRow K o e) (ne : a≠b)
    (left : T a ∧ ∃ p q, T p ∧ T q ∧ K a y p ∧ K y a q ∧ SameProbes Q o o p q)
    (right : T b ∧ ∃ p q, T p ∧ T q ∧ K b y p ∧ K y b q ∧ SameProbes Q o e p q) :
    ∃ x, T x ∧ ¬ Aligned Q e x := by
  have contact {v x : X} (batch : T x ∧
      ∃ p q, T p ∧ T q ∧ K x y p ∧ K y x q ∧ SameProbes Q o v p q) :
      (∃ i, T i ∧ ¬ Aligned Q e i) ∨ (Aligned Q e x ∧ Q x y) := by
    obtain ⟨tx,p,q,tp,tq,xy,yx,same⟩ := batch
    rcases hs_exact_local_decide s x with ex|out
    · rcases hs_store_silent s same with (miss|miss)|po|qo
      · exact .inl ⟨p,tp,miss⟩
      · exact .inl ⟨q,tq,miss⟩
      · subst p
        exact .inr ⟨ex,(d x y).mpr (.inl ⟨o,e,xy,row⟩)⟩
      subst q
      exact .inr ⟨ex,(d x y).mpr (.inr ⟨o,e,yx,row⟩)⟩
    exact .inl ⟨x,tx,out⟩
  rcases contact left with away|⟨ea,ay⟩
  · exact away
  rcases contact right with away|⟨eb,by'⟩
  · exact away
  exact (ne (hs_store_on_line s ea eb ay by')).elim

/-- The larger store itself must contain a transverse point. -/
theorem hs_store_outside (s : hs_exact_local Q e o) (d : Equivalent Q (Links K))
    (row : ConstantRow K o e)
    (blank : cl_emits K S o) (one : cl_emits K S e) (store : cl_store K S T y) :
    ∃ x, T x ∧ ¬ Aligned Q e x := by
  obtain ⟨F,get,_,sep,read⟩ := store
  have seen {v x : X} (fx : F (o,v) x) :
      T x ∧ ∃ p q, T p ∧ T q ∧ K x y p ∧ K y x q ∧ SameProbes Q o v p q := by
    obtain ⟨_,_,tx,_,p,q,tp,tq,xy,yx,same,_⟩ := read (o,v) x fx
    exact ⟨tx,p,q,tp,tq,xy,yx,probes_under d.reverse same⟩
  obtain ⟨x,fx⟩ := get o o blank blank
  obtain ⟨z,fz⟩ := get o e blank one
  refine hs_store_two s d row ?_ (seen fx) (seen fz)
  intro eq
  subst z
  have oe : o=e := congrArg Prod.snd (sep (o,o) (o,e) x x fx fz am_refl)
  exact (hs_exact_local_base s).2.1 (oe ▸ hs_col_blank s.2.1)

theorem hs_fold_store (s : hs_exact_local Q e o) (d : Equivalent Q (Links K))
    (row : ConstantRow K o e)
    (blank : cl_emits K S o) (one : cl_emits K S e) (store : cl_store K S T y) :
    hs_exact_exchange Q e o := by
  obtain ⟨x,_,miss⟩ := hs_store_outside s d row blank one store
  exact hs_exact_local_iff.mpr ⟨s,x,miss⟩

#print axioms hs_store_probe
#print axioms hs_store_silent
#print axioms hs_store_on_line
#print axioms hs_store_two
#print axioms hs_store_outside
#print axioms hs_fold_store
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
