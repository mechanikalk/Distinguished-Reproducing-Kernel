import SignedRecovery
import SignedRigidity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Restrict the consequences of homogeneous rigidity to points, using
    representatives with leading entry zero. Coverage is on rows. -/
theorem hs_plane_rigid (w : rw_marked Q e o f M D P)
    (all : ∀ x, ∃ u, R x u) (zero : J o o)
    (law : hs_rigid Q e o (hs_extend Q e J R) J) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y z u v p, R x u → R y v → R z p → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v p)) ∧
    (∀ a b x y u v, Aligned Q e a → J a b → R x u → R y v →
      (am_mul Q e o a x y ↔ am_mul Q e o b u v)) := by
  obtain ⟨cover,rows,add,mul⟩ := law
  have g := an_group w
  have ro := am_null w
  have oo := (g.reversible.toProbeSum.zero g.origin o).1
  have lift {x u : X} (xu : R x u) : hs_extend Q e J R (o,x) (o,u) := ⟨ro,zero,xu⟩
  have eq {x y u v : X} (xu : R x u) (yv : R y v) : SameRow Q x y ↔ SameRow Q u v := by
    have h := rows _ _ _ _ ro ro (lift xu) (lift yv)
    exact ⟨fun r => (h.mp ⟨am_refl,r⟩).2,fun r => (h.mpr ⟨am_refl,r⟩).2⟩
  have sum {x y z u v p : X} (xu : R x u) (yv : R y v) (zp : R z p) (s : IntrinsicSum Q x y z) :
      IntrinsicSum Q u v p :=
    (add _ _ _ _ _ _ ro ro (lift xu) (lift yv) (lift zp) oo s).2
  have scale {a b x y u v : X} (ab : J a b) (xu : R x u) (yv : R y v) (m : am_mul Q e o a x y) :
      am_mul Q e o b u v :=
    (mul _ _ _ _ a b ro (lift xu) (lift yv) ab ⟨am_zero_right w (ad_axis w m),m⟩).2
  refine ⟨?_,fun _ _ _ _ => eq,?_,?_⟩
  · intro u
    obtain ⟨A,_,V,h,_,vu⟩ := cover (o,u) ro
    exact ⟨A.2,V.2,h.2.2,vu⟩
  · intro x y z u v p xu yv zp
    refine ⟨sum xu yv zp,?_⟩
    intro uv
    obtain ⟨t,xy⟩ := g.reversible.toProbeSum.total x y
    obtain ⟨r,tr⟩ := all t
    have tz := (eq tr zp).mpr (g.single (sum xu yv tr xy) uv)
    exact (ag_rows w am_refl am_refl tz).mp xy
  intro a b x y u v ra ab xu yv
  refine ⟨scale ab xu yv,?_⟩
  intro bu
  obtain ⟨t,ax,_⟩ := am_total w ra x
  obtain ⟨r,tr⟩ := all t
  have ty := (eq tr yv).mpr (am_congr w (scale ab xu tr ax) bu am_refl am_refl)
  exact am_move w ax am_refl am_refl ty

theorem hs_extend_defined (w : rw_marked Q e o f M D P) (all : ∀ x, ∃ u, R x u) :
    hs_defined Q e (hs_extend Q e (SameRow Q) R) ∧
    hs_defined Q e (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨hs_extend_total all (fun a _ => ⟨a,am_refl⟩),hs_extend_total all ?_⟩
  intro a ra
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  exact ⟨b,ab⟩

/-- No linearity, homogeneity, injectivity or surjectivity is a premise
    of either implication. The leading row is fixed or conjugated. -/
theorem hs_table_rigid (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y u v) →
      hs_rigid Q e o (hs_extend Q e (SameRow Q) R) (SameRow Q)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y v u) →
      hs_rigid Q e o (hs_extend Q e (am_star Q e o) R) (am_star Q e o)) := by
  obtain ⟨total,other⟩ := hs_extend_defined w all
  exact ⟨fun h => hs_preserving_rigid w ((hs_table_iff w first second all).mp h true) total,
    fun h => hs_reversing_rigid w ((hs_table_reverse_iff w first second all).mp h true) other⟩

#print axioms hs_plane_rigid
#print axioms hs_extend_defined
#print axioms hs_table_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
