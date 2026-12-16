import SignedRayTransport
import SignedFrameShift
import ReturnArithmeticSlides
import ReturnLocalWeak

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Ordinary paired access to the live axis. There is no shared
    column, prescribed translation or condition on its inverse. -/
def hs_shift_plane (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ hs_perp_motion Q R ∧ R f e ∧
  ¬ Aligned Q e f ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
  ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a

/-- Only the reference placement has to be perpendicular. All other
    placements of R are required to preserve contacts. -/
def hs_local_plane (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (Bridge Q Q R ∧ sx_quiet Q f e) ∧ R f e ∧
  ¬ Aligned Q e f ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
  ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a

theorem hs_local_forget (s : hs_shift_plane Q e o f R) : hs_local_plane Q e o f R := by
  obtain ⟨sym,zero,rot,fe,off,cover,turn,axes⟩ := s
  exact ⟨sym,zero,⟨rot.1,fun t r et =>
    rot.2 f e fe t (total_aligned_flip (rw_align r)) (sym _ _ et)⟩,fe,off,cover,turn,axes⟩

theorem hs_shift_marks (s : hs_local_plane Q e o f R) :
    ¬ Origin Q e ∧ ¬ Origin Q f ∧ sx_quiet Q e f ∧ sx_quiet Q f e := by
  obtain ⟨sym,zero,⟨d,quiet⟩,fe,off,cover,_,axes⟩ := s
  obtain ⟨t,_,ft⟩ := (cover f).resolve_right off
  have nf : ¬ Origin Q f := fun z => z t ft
  refine ⟨fun z => nf ((d.origin fe).mpr z),nf,?_,quiet⟩
  intro u eu fu
  rcases axes (rw_align eu) with blank|⟨_,_,h,step⟩
  · exact zero f ((blank f).mpr (sym _ _ fu))
  have p := rw_motion_reflect sym axes (fun all => off (all f)) h
  exact oc_quiet sym p step quiet f (.inl rfl) (sym _ _ fu)

theorem hs_shift_axis (s : hs_local_plane Q e o f R) (ea : Aligned Q e a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H e a := by
  obtain ⟨sym,zero,_,_,off,_,_,test⟩ := s
  rcases test ea with oa|⟨H,G,h,hit⟩
  · exact .inl (fun t at' => zero t ((oa t).mpr at'))
  exact .inr ⟨H,G,rw_motion_reflect sym test (fun all => off (all f)) h,hit⟩

theorem hs_shift_line (s : hs_local_plane Q e o f R) (x : X) :
    sx_quiet Q f x ↔ Aligned Q e x := by
  refine ⟨fun silent => (s.2.2.2.2.2.1 x).resolve_left
    (fun ⟨t,ft,xt⟩ => silent t ft xt),?_⟩
  intro ex
  rcases hs_shift_axis s ex with zero|⟨_,_,h,step⟩
  · exact fun t _ => zero t
  exact oc_quiet s.1 h step s.2.2.1.2

theorem hs_local_split (s : hs_local_plane Q e o f R) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have d := s.2.2.1.1
  have fe := s.2.2.2.1
  obtain ⟨b,bx⟩ := d.right x
  rcases s.2.2.2.2.2.1 b with ⟨t,ft,bt⟩|eb
  · obtain ⟨v,tv,_,ev⟩ := d.ray fe ft
    exact .inl ⟨v,ev,(d.edge bx tv).mp bt⟩
  exact .inr (rr_quiet d fe bx ((hs_shift_line s b).mpr eb))

/-- Move an arbitrary point to the axis. A transverse contact
    becomes an axial contact after applying the chosen symmetry.
    The only local changes of direction used are those at e. -/
theorem hs_shift_turn (s : hs_local_plane Q e o f R) (x : X) :
    ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have cover := s.2.2.2.2.2.1
  rcases cover x with ⟨t,ft,xt⟩|ex
  · have axis := fun {a} => hs_shift_axis s (a := a)
    obtain ⟨sym,_,rot,fe,_,_,turn,_⟩ := s
    obtain ⟨y,xy⟩ := rot.1.left x
    obtain ⟨u,tu,_,eu⟩ := rot.1.ray fe ft
    have yu := (rot.1.edge xy tu).mp xt
    obtain ⟨H,G,p,eu'⟩ := (axis (rw_align eu)).resolve_left
      (fun z => z y (sym _ _ yu))
    have localTurn : ∀ t, Q t e →
        ∃ a V, Bridge Q Q V ∧ V t a ∧ ∃ A B, sc_pair Q A B ∧ A e a := by
      intro t te
      obtain ⟨a,V,g,ta,ea⟩ := turn t te
      exact ⟨a,V,g,ta,(axis ea).resolve_left
        (fun z => (g.origin ta).mpr z e te)⟩
    obtain ⟨b,D,d,yb,eb⟩ := lc_touch sym localTurn p eu' yu
    exact ⟨b,_,bridge_chain rot.1 d,⟨y,xy,yb⟩,eb⟩
  have id : Bridge Q Q Eq := ⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact ⟨x,Eq,id,rfl,ex⟩

/-- Coverage now holds on every live line. -/
theorem hs_shift_orbit (s : hs_local_plane Q e o f R)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y) :
    ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := hs_shift_turn s x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := (hs_shift_axis s ea).resolve_left (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := (hs_shift_axis s eb).resolve_left (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

/-- The case split for contacts on an arbitrary live direction is
    obtained from the original cover, with repeated names allowed. -/
theorem hs_shift_test (s : hs_local_plane Q e o f R) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  obtain ⟨a,_,d,ka,ea⟩ := hs_shift_turn s k
  obtain ⟨y,xy⟩ := d.left x
  obtain ⟨H,G,p,ha⟩ := (hs_shift_axis s ea).resolve_left (fun z => nk ((d.origin ka).mpr z))
  have sym := s.1
  rcases hs_local_split s y with ⟨t,rt,yt⟩|ey
  · have at' := total_aligned_flip ((p.1.2.2 ha t).mp (total_aligned_flip (rw_align rt)))
    obtain ⟨v,tv⟩ := d.right t
    exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned d ka tv).mpr at')) ((d.edge xy tv).mpr yt))
  right
  apply rr_quiet d.flip ka xy
  intro t rt yt
  obtain ⟨u,ru,r⟩ := total_aligned_flip ((p.1.2.2 ha t).mpr (total_aligned_flip (rw_align rt)))
  exact ey u ru ((rw_column sym r).mpr yt)

#print axioms hs_shift_plane
#print axioms hs_local_plane
#print axioms hs_local_forget
#print axioms hs_shift_marks
#print axioms hs_shift_axis
#print axioms hs_shift_line
#print axioms hs_local_split
#print axioms hs_shift_turn
#print axioms hs_shift_orbit
#print axioms hs_shift_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
