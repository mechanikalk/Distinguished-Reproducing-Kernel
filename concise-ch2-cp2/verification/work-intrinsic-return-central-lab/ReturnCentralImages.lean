import ReturnCentralProduct

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- Two skew-adjoint scalars commute after multiplying each by
the nonzero skew part of the tested cell. Cancel it twice. -/
theorem zcn_skew (p : Spine Q e f o)
    (ij : Adjoint Q e f i j) (ne : i ≠ j)
    (first : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a i r →
      Times Q e f b i s → Times Q e f r b z → Times Q e f s a z)
    (second : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a j r →
      Times Q e f b j s → Times Q e f r b z → Times Q e f s a z)
    (xy : Adjoint Q e f x y) (xz : Plus Q e f x y o)
    (kl : Adjoint Q e f k l) (kz : Plus Q e f k l o) : CommutesAt Q e f x k := by
  obtain ⟨d,v,sum,dv,dz,live⟩ := zcn_part p ij ne
  obtain ⟨_,xd⟩ := p.product xy.radial dv.radial
  obtain ⟨_,kd⟩ := p.product kl.radial dv.radial
  obtain ⟨dx,fx,_⟩ := zcn_fixed_product p (zcn_subtract p sum first second) dv dz xy xz xd
  obtain ⟨dk,_,comm⟩ := zcn_fixed_product p (zcn_subtract p sum first second) dv dz kl kz kd
  obtain ⟨_,prod⟩ := p.product (product_axis xd) dv.radial
  have left := commute_factor p live dk ⟨_,prod,commute_reassociate p dx xd prod⟩ (comm fx)
  obtain ⟨_,xk,kx⟩ := left
  obtain ⟨_,r,s⟩ := commute_factor p live dx ⟨_,kd,dk⟩ ⟨_,kx,xk⟩
  exact ⟨_,s,r⟩

variable {x' y' t' u' v' w' z' a' b' r' s' h' : Y}
variable {L W : Y → Y → Prop}

/-- Evaluate the same marked cell twice, once on the forward pair
of labels and once on the backward pair of labels. -/
theorem zcn_images (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (pair : Projective.pairing R E x' y' t')
    (du : F u u') (dv : F v v') (dw : F w w') (dz : F z z')
    (m : sc_pair R L W) (ea : L E a') (be : W b' E) (ab : Adjoint R E I a' b')
    (xu : L x' u') (yv : L y' v') (wx : W w' x') (zy : W z' y')
    (at' : Times R E I a' t' r') (bt : Times R E I b' t' s') (rb : Times R E I r' b' h') :
    ent_same Q u v w z ↔ Times R E I s' a' h' := by
  have n := rb_shift_back (sc_swap (fun _ _ => p.symmetric) m)
  have hit := pair_move p (sc_parallel p m) (sc_parallel p m)
    (sc_fixed p m) (sc_fixed p m) ea ea ab xu yv pair at' rb
  obtain ⟨_,sa⟩ := p.product (product_axis bt) ab.radial
  have fixed := sc_fixed p n
  have rev := pair_move p (M:=fun x z => W z x) (N:=fun x z => W z x)
    (sc_parallel p n) (sc_parallel p n)
    fixed fixed be be (ab.reverse p) wx zy pair bt sa
  apply (zcn_value g d de sep distinct p du dv dw dz hit).trans
  exact ⟨fun same => pair_unique p rev same ▸ sa,
    fun h => p.incidence.rays.single sa h ▸ rev⟩

/-- A single fixed cell, under all paired motions, gives the
middle-entry identity with no scalar law supplied by the test. -/
theorem zcn_test (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t') :
    (∀ A B, sc_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y → ent_same Q u v w z) ↔
    ∀ {a b r s h}, Adjoint R E I a b → Times R E I a t' r →
      Times R E I b t' s → Times R E I r b h → Times R E I s a h := by
  constructor
  · intro test a b r s h ab at' bt rb
    have axis := rs_orbit_map d de dz sep (uc_initial g)
    rcases ct_partner axis ab.radial with rfl|⟨L,W,m,ea⟩
    · obtain rfl := p.incidence.rays.single at' (p.times_zero_left pair.1)
      exact p.incidence.rays.single (p.times_zero_left ab.1) rb ▸ p.times_zero_right (product_axis bt)
    obtain ⟨b',be⟩ := m.2.1.2.1 E
    have eq := adjoint_unique p (rs_adjoint p anc m ea be) ab
    subst b'
    obtain ⟨u',xu⟩ := m.1.1 x'
    obtain ⟨v',yv⟩ := m.1.1 y'
    obtain ⟨w',wx⟩ := m.2.1.2.1 x'
    obtain ⟨z',zy⟩ := m.2.1.2.1 y'
    obtain ⟨u,du⟩ := d.right u'
    obtain ⟨v,dv⟩ := d.right v'
    obtain ⟨w,dw⟩ := d.right w'
    obtain ⟨z,dz'⟩ := d.right z'
    exact (zcn_images g d de sep distinct p pair du dv dw dz' m ea be ab xu yv wx zy at' bt rb).mp
      (test _ _ (ir_pair d.flip m) u v w z ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩
        ⟨_,_,dw,dx,wx⟩ ⟨_,_,dz',dy,zy⟩)
  intro test A B m u v w z xu yv wx zy
  obtain ⟨u',du⟩ := d.left u
  obtain ⟨v',dv⟩ := d.left v
  obtain ⟨w',dw⟩ := d.left w
  obtain ⟨z',dz'⟩ := d.left z
  have n := ir_pair d m
  obtain ⟨a,ea⟩ := n.1.1 E
  obtain ⟨b,be⟩ := n.2.1.2.1 E
  have ab := rs_adjoint p anc n ea be
  obtain ⟨_,at'⟩ := p.product ab.radial pair.1
  obtain ⟨_,bt⟩ := p.product ab.1 pair.1
  obtain ⟨_,rb⟩ := p.product (product_axis at') ab.1
  exact (zcn_images g d de sep distinct p pair du dv dw dz' n ea be ab
    ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩ ⟨_,_,dw,dx,wx⟩ ⟨_,_,dz',dy,zy⟩ at' bt rb).mpr
    (test ab at' bt rb)
#print axioms zcn_skew
#print axioms zcn_images
#print axioms zcn_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

