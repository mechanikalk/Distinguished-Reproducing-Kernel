import ReturnContactPath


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

/-- Pull back the contact of a proposed nonexceptional image. -/
theorem ct_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (off : sx_quiet Q e o)
    (d : rb_turn Q D) (oy : D o y) (ey : Aligned Q e y) : y=o := by
  rcases ct_partner loc (ct_aligned neq loc ey) with eq|⟨_,_,p,py⟩
  · exact eq
  apply False.elim
  apply ge_contact_active sym sh
  intro b rb eb
  obtain ⟨t,rt,yt⟩ := (rb_contact_move sym p py).mp ⟨b,rb,eb⟩
  have yo : Radial Q e y := ct_aligned neq loc ey
  obtain ⟨M,N,m,et⟩ := (ct_partner loc rt).resolve_left fun eq =>
    off y yo (eq ▸ sym _ _ yt)
  have pair := sc_join (rb_shift_back p) m
  obtain ⟨x,z,ox,yz,xz⟩ := d.2.2.2 _ _ pair o y oy
  have row := sc_row pair yz (show _ from ⟨e,py,et⟩)
  exact ge_contact_avoid sym sh off pair ox
    ((d.2.2.1 oy xz).mpr (sym _ _ ((row y).mpr (sym _ _ yt))))

theorem ct_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
  obtain ⟨y,_,d,oy,ey⟩ := turn o
  have eq := ct_image sym neq sh loc off d oy ey
  refine ⟨eq ▸ ct_aligned neq loc ey,?_⟩
  rintro ⟨_,_,p,eo⟩
  apply ge_contact_active sym sh
  intro t rt et
  obtain ⟨x,rx,ox⟩ := (rb_contact_move sym p eo).mp ⟨t,rt,et⟩
  exact off x rx ox

/-- If every motion fixes the mark, all reachable axial names
    coincide with it. The identity then walks the entire layer run. -/
theorem ct_stationary (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (fixed : rb_still Q e) :
    ge_axis Q e o := by
  obtain ⟨S,r,hit,ret⟩ := loc.1
  have walk := r (fun T => ge_walk Q e Eq T e)
    (fun _ first _ => first _ rfl)
    (fun _ h _ first step => step _ _ _ (h _ first step) rfl)
  obtain ⟨_,a,_,_,ae,_⟩ := sh
  have test : ge_cross Q e Eq Eq := by
    intro M N m
    obtain ⟨y,ey⟩ := m.1.1 e
    obtain ⟨t,at'⟩ := m.2.1.1 a
    exact ⟨a,y,y,a,t,sym _ _ ae,ey,rfl,rfl,at',(m.2.2 ey at').mp (sym _ _ ae)⟩
  intro x rx
  rcases ct_partner loc rx with eq|⟨M,N,m,ex⟩
  · exact .inl eq
  have pin := ((loc.2 _ (.inl rfl)).resolve_left neq).2 x (fixed M N m x ex)
  subst x
  exact .inr ⟨_,_,_,sc_refl Q,test,walk,hit,fun _ h => ct_aligned neq loc (ret _ h)⟩

/-- The single return at e and bare reachability suffice for isolation.
    No powered motion, root, or commutation test enters this argument. -/
theorem ct_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o := by
  obtain ⟨ro,lost⟩ := ct_exception sym neq sh loc turn off
  have fixed : rb_still Q o := by
    intro M N m z oz
    have rz := ct_aligned neq loc ((m.1.2.2 oz e).mp ⟨o,ro,fun _ => Iff.rfl⟩)
    rcases ct_partner loc rz with rfl|⟨_,_,p,ez⟩
    · exact fun _ => Iff.rfl
    exact (lost ⟨_,_,sc_join p (rb_shift_back m),z,ez,oz⟩).elim
  intro t ot
  apply off t _ ot
  right
  rintro ⟨x,ex,tx⟩
  have still := rb_still_next sym (rb_still_next sym (rb_still_next sym fixed ot) tx)
    (sym _ _ ex)
  have law := ge_local sym (rb_shift_live sym sh) neq (ct_stationary sym neq sh loc still)
  exact ge_contact_moving sym neq sh law turn off still

#print axioms ct_image
#print axioms ct_exception
#print axioms ct_stationary
#print axioms ct_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
