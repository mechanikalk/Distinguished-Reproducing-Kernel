import BWsHarmonic2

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The same cleared harmonic prefix through 2(sx)² costs at most
    4s² times the prefix through x. Use the additive bound on the
    square and the multiplicative bound on its dilation by 2s². -/
theorem bws_harmonic (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x i) (ii : am_mul Q e o i i m) (mn : IntrinsicSum Q m m n)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n v)
    (ss : am_mul Q e o s s d) (dd : IntrinsicSum Q d d a) (aa : IntrinsicSum Q a a b)
    (bu : am_mul Q e o b u y) : Within Q e o v y := by
  have grp := an_group w
  have data := bnp_part w (ba_ones w) hl
  have rule := bmag_ones w hl cover
  obtain ⟨z,hz,xx⟩ := cd_mul w hx hx
  have nz := aq_live w xx nx nx
  have hd := count_mul w hs hs ss
  have nd := aq_live w ss ns ns
  have ha := count_add w hd hd dd
  have na : ¬ SameRow Q a o := fun ao => nd
    (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp dd)).1
  have dz := aq_quad w sx sx ss xx ii
  obtain ⟨n',_,az'⟩ := cd_mul w ha hz
  have az := am_move w az' am_refl am_refl (grp.single (ad_right w grp dd dz dz az') mn)
  have zn := divisor_within w hz (aq_live w az na nz) ⟨a,ha,aq_comm w az (cd_axis w hz)⟩
  have xz := count_square_bound w hx xx
  obtain ⟨hu,seen⟩ := biv_seen w left (fun _ _ _ _ _ => bnp_count w)
  obtain ⟨j,t,hj,nj,ej,jt,g,hg,tg⟩ := seen e (count_one w) (am_one_live w) (be_pos w hx nx)
  have en := within_trans w (be_pos w hx nx) (within_trans w xz zn)
  have je : Within Q e o j n := by
    obtain ⟨r,hr,er⟩ := en
    exact ⟨r,hr,(ag_rows w ej am_refl am_refl).mp er⟩
  have lt' := am_congr w (rule j t hj nj je jt).2
    (show am_mul Q e o e t t from am_one_left) (am_rev ej) am_refl
  have lu : Within Q e o l u := ⟨g,hg,(ag_rows w lt' am_refl am_refl).mpr tg⟩
  obtain ⟨k,hk,kx⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨r,short⟩ := bo_exists w data (rc_null am_refl) hk
  obtain ⟨p,square⟩ := bo_exists w data (rc_null am_refl) hz
  obtain ⟨c,_,ur,_,pc,_⟩ := bws_harmonic_stack w data hl rule hx nx left hu lu hk kx xx
    zn short square
  have ru := (bsz_flat_mono w data (fun _ _ _ _ => bnp_count w) hk hx
    ⟨e,count_one w,kx⟩ short left).2
  obtain ⟨q,uu⟩ := grp.reversible.toProbeSum.total u u
  have pq := within_trans w pc (bds_harmonic_add w (bo_inside w) ru ur uu)
  have hp := (biv_seen w square (fun _ _ _ _ _ => bnp_count w)).1
  have up := (bsz_flat_mono w data (fun _ _ _ _ => bnp_count w) hx hz xz left square).2
  obtain ⟨h,hh,ha'⟩ := (rc_cases ha).resolve_left na
  obtain ⟨r',prior⟩ := bo_exists w data (rc_null am_refl) hh
  obtain ⟨_,A,_,ap,_,vA⟩ := bws_harmonic_stack w data hl rule hz nz square hp
    (within_trans w lu up) hh ha' az (bo_inside w) prior right
  obtain ⟨r,_,au⟩ := cd_mul w ha hu
  obtain ⟨g,_,aq⟩ := cd_mul w ha (count_add w hu hu uu)
  have gy := grp.single (ag_distrib w uu au au aq) (ad_right w grp aa au au bu)
  exact within_trans w vA (be_mono w ha pq ap (am_move w aq am_refl am_refl gy))

#print axioms bws_harmonic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
