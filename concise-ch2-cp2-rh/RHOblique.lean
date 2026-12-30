import RHProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Project onto the line of A along the polar of B. The graph evaluates
    h(U,B) / h(A,B) on A. It imposes no symmetry on the two lines. -/
def Oblique (Q : X → X → Prop) (e o : X) (sign : Bool) (A B U V : X × X) :=
  ∃ d a i, hs_form Q e o sign A B d ∧ ¬ SameRow Q d o ∧ hs_form Q e o sign U B a ∧
    am_mul Q e o i d a ∧ hs_smul Q e o i A V

theorem oblique_at (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B d) (ub : hs_form Q e o sign U B a) :
    Oblique Q e o sign A B U V ↔
      ¬ SameRow Q d o ∧ ∃ i, am_mul Q e o i d a ∧ hs_smul Q e o i A V := by
  constructor
  · rintro ⟨_,_,i,hh,nh,other,mul,scale⟩
    have eq := hs_unique w hh ab
    exact ⟨fun z => nh (am_trans eq z),i,am_move w mul am_refl eq (hs_unique w other ub),scale⟩
  rintro ⟨nd,i,mul,scale⟩
  exact ⟨d,a,i,ab,nd,ub,mul,scale⟩

theorem oblique_total (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o) (ra : Aligned Q e U.1) :
    ∃ V, Oblique Q e o sign A B U V := by
  obtain ⟨a,ub⟩ := hs_total w sign ra (hs_args w ab).2 U.2 B.2
  obtain ⟨i,id'⟩ := ap_divide w (hs_axis w ab) (hs_axis w ub) nd
  obtain ⟨V,iv⟩ := carrier_scale w (ad_axis w id') A
  exact ⟨V,d,a,i,ab,nd,ub,id',iv⟩

theorem oblique_single (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign A B U V) (two : Oblique Q e o sign A B U W) :
    SameRow Q V.1 W.1 ∧ SameRow Q V.2 W.2 := by
  obtain ⟨d,a,i,ab,nd,ub,id',iv⟩ := one
  obtain ⟨_,j,jd,jw⟩ := (oblique_at w ab ub).mp two
  have div := hs_div_unique w ((hs_div_exact w (hs_axis w ab) nd).mpr id')
    ((hs_div_exact w (hs_axis w ab) nd).mpr jd) am_refl am_refl
  exact ⟨am_congr w iv.1 jw.1 div am_refl,am_congr w iv.2 jw.2 div am_refl⟩

theorem oblique_fix (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o) :
    Oblique Q e o sign A B A A :=
  (oblique_at w ab ab).mpr ⟨nd,e,am_one_left,am_one_left,am_one_left⟩

theorem oblique_out (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign A B U V) : Aligned Q e V.1 := by
  obtain ⟨_,_,_,ab,_,_,_,iv⟩ := one
  exact am_closed w iv.1 (hs_args w ab).1

/-- The first evaluation leaves the comparison with B unchanged. -/
theorem oblique_preserves (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign A B U V) :
    ∃ a, hs_form Q e o sign U B a ∧ hs_form Q e o sign V B a := by
  obtain ⟨_,a,_,ab,_,ub,id',iv⟩ := one
  exact ⟨a,ub,hs_first w ab iv.1 iv.2 id'⟩

/-- Applying the graph twice gives exactly the original graph,
    including all output names in a contact row. -/
theorem oblique_idempotent (w : rw_marked Q e o f M D P) :
    Chain (Oblique Q e o sign A B) (Oblique Q e o sign A B) U W ↔
      Oblique Q e o sign A B U W := by
  constructor
  · rintro ⟨V,first,second⟩
    obtain ⟨a,ub,vb⟩ := oblique_preserves w first
    obtain ⟨d,_,_,ab,_⟩ := first
    exact (oblique_at w ab ub).mpr ((oblique_at w ab vb).mp second)
  intro first
  obtain ⟨a,ub,wb⟩ := oblique_preserves w first
  obtain ⟨d,_,_,ab,_⟩ := id first
  exact ⟨W,first,(oblique_at w ab wb).mpr ((oblique_at w ab ub).mp first)⟩

theorem oblique_dyad (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o) :
    ∃ C i, am_mul Q e o i d e ∧ hs_smul Q e o i A C ∧
      Dyad Q e o sign B C (Oblique Q e o sign A B) := by
  obtain ⟨i,ri,_,_,di,id',_⟩ := am_inverse w (hs_axis w ab) nd
  obtain ⟨C,ic⟩ := carrier_scale w ri A
  refine ⟨C,i,id',ic,(hs_args w ab).2,am_closed w ic.1 (hs_args w ab).1,
    fun _ => oblique_total w ab nd,?_⟩
  intro U V act
  obtain ⟨_,a,_,_,_,ub,_⟩ := id act
  obtain ⟨_,j,jd,jv⟩ := (oblique_at w ab ub).mp act
  exact ⟨a,ub,carrier_factor w (am_compose w jd di (am_one_right w (ad_axis w jd))) ic jv⟩

theorem oblique_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o) :
    CarrierTrace Q e o f (Oblique Q e o sign A B) t ↔ t = e := by
  obtain ⟨C,i,id',ic,dy⟩ := oblique_dyad w ab nd
  have unit := hs_first w ab ic.1 ic.2 id'
  exact (dyad_trace w pin dy).trans
    ⟨fun h => pin (rw_exact pin am_unit) (hs_unique w h unit),fun h => by cases h; exact unit⟩

theorem oblique_add (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign Z W A B) (two : Oblique Q e o sign Z W C E)
    (ac : IntrinsicSum Q A.1 C.1 F.1) (ac' : IntrinsicSum Q A.2 C.2 F.2)
    (be : IntrinsicSum Q B.1 E.1 G.1) (be' : IntrinsicSum Q B.2 E.2 G.2) :
    Oblique Q e o sign Z W F G := by
  obtain ⟨d,a,i,zz,nd,az,id',iz⟩ := one
  obtain ⟨_,b,j,hh,_,cz,mul,jz⟩ := two
  have jd := am_move w mul am_refl (hs_unique w hh zz) am_refl
  have group := an_group w
  obtain ⟨k,ij⟩ := group.reversible.toProbeSum.total i j
  have rk := an_sum_axis w (ad_axis w id') (ad_axis w jd) ij
  obtain ⟨c,kd,_⟩ := am_total w rk d
  have sum {a b c x : X} (ia : am_mul Q e o i x a) (jb : am_mul Q e o j x b)
      (ab : IntrinsicSum Q a b c) : am_mul Q e o k x c := by
    obtain ⟨_,kx,_⟩ := am_total w rk x
    exact am_move w kx am_refl am_refl (group.single (ad_right w group ij ia jb kx) ab)
  exact ⟨d,c,k,zz,nd,hs_add w az cz ac ac' (ad_right w group ij id' jd kd),kd,
    sum iz.1 jz.1 be,sum iz.2 jz.2 be'⟩

theorem oblique_smul (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign Z W A B) (input : hs_smul Q e o i A C)
    (output : hs_smul Q e o i B E) : Oblique Q e o sign Z W C E := by
  obtain ⟨d,a,j,zz,nd,az,jd,jz⟩ := one
  have ri := ad_axis w input.1
  obtain ⟨k,ij,_⟩ := am_total w ri j
  obtain ⟨b,ia,_⟩ := am_total w ri a
  exact ⟨d,b,k,zz,nd,hs_first w az input.1 input.2 ia,am_compose w ij jd ia,
    am_compose w ij jz.1 output.1,am_compose w ij jz.2 output.2⟩

#print axioms oblique_add
#print axioms oblique_smul
#print axioms Oblique
#print axioms oblique_at
#print axioms oblique_total
#print axioms oblique_single
#print axioms oblique_fix
#print axioms oblique_out
#print axioms oblique_preserves
#print axioms oblique_idempotent
#print axioms oblique_dyad
#print axioms oblique_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
