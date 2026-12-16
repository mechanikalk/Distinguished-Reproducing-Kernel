import ReturnRigidSplit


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

/-- Two points on the reference axis sharing a neighbor coincide.
    The paired motion for the second point transfers alignment. -/
theorem rr_contact (h : rb_constraints Q e o) (neq : e≠o)
    (rx : Radial Q e x) (ry : Radial Q e y) (xt : Q x t) (yt : Q y t) : x=y := by
  obtain ⟨g,c⟩ := rr_previous h neq
  rcases rb_shift_partner (rb_shift_live h.1 h.2.1) h.2.2.1 ry with eq|⟨_,_,p,ey⟩
  · exact (g.2.1 t (eq ▸ yt)).elim
  have xe := total_aligned_flip (show Aligned Q e x from ⟨x,rx,fun _ => Iff.rfl⟩)
  obtain ⟨a,r,row⟩ := (p.1.2.2 ey x).mp xe
  obtain rfl := r.resolve_right fun miss => miss ⟨t,xt,(row _).mpr yt⟩
  exact (ir_distinct g (ir_shorten g c).2 ry (fun v => row v))

theorem rr_stage_axis (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat)
    (hx : Growth.Stage (Dual Q e true) n x) : Radial Q e x := by
  obtain ⟨links,read⟩ := ir_read g c
  induction n with
  | zero =>
    right
    rintro ⟨t,_,xt⟩
    exact hx t ((links _ _).mp xt)
  | succ n ih =>
    rcases hx with old|⟨a,b,_,_,ab⟩
    · exact ih old
    obtain ⟨z,rz,_,unique⟩ := read a b
    exact (unique x ab).symm ▸ rz

/-- The new diagonal value has an incidence witness absent from
    every old row, even with arbitrary repeated names off the axis. -/
theorem rr_new (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    ∃ m z t, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z ∧
      Q z t ∧ ∀ x, S x → ¬ Q x t := by
  obtain ⟨g,c⟩ := rr_previous h neq
  obtain ⟨k,links,_⟩ := dc_outcome g c
  obtain ⟨refl,_,_,least,neighbor⟩ := rg_radial k
  obtain ⟨m,z,sm,seen,above⟩ := (ir_growth k n).2.2
  have nz : ¬ Origin (Links (Dual Q e true)) z :=
    fun zero => above ⟨m,sm,(least z).mp zero m⟩
  obtain ⟨t,hit⟩ := neighbor z nz
  have zt := (links _ _).mpr hit
  refine ⟨m,z,t,sm,seen,above,zt,?_⟩
  intro x sx xt
  have eq := rr_contact h neq (rr_stage_axis g c n sx)
    (rr_stage_axis g c (n+1) seen.2.2.1) xt zt
  exact above ⟨z,eq ▸ sx,refl z⟩

#print axioms rr_contact
#print axioms rr_stage_axis
#print axioms rr_new
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
