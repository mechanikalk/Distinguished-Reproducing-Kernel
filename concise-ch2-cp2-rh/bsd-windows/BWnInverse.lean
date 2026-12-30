import BWnInversePay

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

/-- Exclude prime directions from the spacings in the last pass.
    A new prime splits the charge in two disjoint parts. A repeated
    prime does not change the reading and costs nothing. -/
theorem bwn_inverse_remove (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (hk : rc_count Q e o k)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ d b R s v x, rc_count Q e o d → ¬ SameRow Q d o → am_mul Q e o d t b →
      BWnPay Q e o (BODiv Q e o F) n k d b R → BOScan Q e o R o n s →
      BOScan Q e o (BKStride Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) d) o n v →
      am_mul Q e o k v x → Box Q e o x s := by
  have ones := ba_ones w
  have next := bo_repeat_data w data
  refine count_prime_induction w ht nt (fun j =>
    ∀ d b R s v x, rc_count Q e o d → ¬ SameRow Q d o → am_mul Q e o d j b →
      BWnPay Q e o (BODiv Q e o F) n k d b R → BOScan Q e o R o n s →
      BOScan Q e o (BKStride Q e o (BDsPass Q e o (BSpRough Q e o j (BAOnes Q e)) F) d) o n v →
      am_mul Q e o k v x → Box Q e o x s) ?_ ?_
  · intro j je d b R s v x hd nd dj pay scan hit kv
    have hj := count_move w (count_one w) (am_rev je)
    have nj := fun jo => am_one_live w (am_trans (am_rev je) jo)
    have rough := bsp_rough_data w ones hj nj
    have eq : BOAgree Q e o (BODiv Q e o F)
        (BDsPass Q e o (BSpRough Q e o j (BAOnes Q e)) F) := by
      intro i u y hi ni read pass
      have std := bds_data w ones data
      obtain ⟨z,line⟩ := std.1 i hi ni
      have uz := am_rev (ba_fold_column w data hi ni (bo_inside w) line read)
      refine am_trans uz (bds_change w rough data ?_ i z y hi ni line pass)
      rintro a m l _ _ me (⟨no,_⟩|⟨_,le⟩)
      · exact (no (fun p hp pa pj => bsp_avoid_unit w a p hp pa
          (cd_move w pj am_refl je))).elim
      exact am_trans me (am_rev le)
    obtain ⟨u,read⟩ := (bwn_inverse_scans w next hn).1 d hd nd
    have uv := bwn_inverse_agree w (bds_data w rough data) eq hd nd read hit
    have db := am_congr w (am_one_right w (cd_axis w hd)) dj am_refl (am_rev je)
    exact bwn_inverse_single w next hd nd hn db pay scan read (am_move w kv am_refl (am_rev uv) am_refl)
  intro p i j hp hi ni prev pi' d b R s v x hd nd dj pay scan hit kv
  have old := bsp_rough_data w ones hi ni
  have new := bsp_rough_data w ones (count_mul w hp.1 hi pi') (aq_live w pi' hp.2.1 ni)
  have src := bds_data w old data
  have dst := bds_data w new data
  obtain ⟨a,ha,di⟩ := cd_mul w hd hi
  have ab : CountDvd Q e o a b :=
    ⟨p,hp.1,aq_comm w (packet_commute w di pi' dj) (cd_axis w ha)⟩
  obtain ⟨u,read⟩ := (bwn_inverse_scans w src hn).1 d hd nd
  rcases cd_decide w hp.1 hi with yes|no
  · have vu := bwn_inverse_agree w src
      (bds_change w old data (bsp_rough_dup w ones hp hi pi' yes)) hd nd hit read
    refine prev d a R s u x hd nd di ?_ scan read (am_move w kv am_refl vu am_refl)
    intro m y hm nm mn my
    obtain ⟨hy,get⟩ := pay m y hm nm mn my
    exact ⟨hy,fun dm ma => get dm (cd_trans w ma ab)⟩
  obtain ⟨r,hr,dp⟩ := cd_mul w hd hp.1
  have nr := aq_live w dp nd hp.2.1
  obtain ⟨l,h,left,right,lh⟩ := biv_split w hr scan
  obtain ⟨one,two⟩ := bwn_inverse_branch w hp no nd dp di ab pay
  obtain ⟨y,mid⟩ := (bwn_inverse_scans w src hn).1 r hr nr
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨Y,ky,_⟩ := am_total w (cd_axis w hk) y
  have rel := bds_diff w old new data hp (bds_cut w hp hi pi' no)
  have sub := bwn_inverse_stride w src dst hp rel hd nd dp read mid hit
  exact bq_box_diff w (prev d a _ l u U hd nd di one left read ku)
    (prev r b _ h y Y hr nr (am_compose w dp pi' dj) two right mid ky)
    (ag_distrib w sub kv ky ku) lh

/-- A finite bound for the original signed first sum using each spacing
    of the next layer at most once at this very endpoint. -/
theorem bwn_inverse (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (prices : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
      rc_count Q e o y ∧ ∀ v x, BOScan Q e o (BKStride Q e o (BODiv Q e o F) i) o n v →
        am_mul Q e o k v x → Box Q e o x y)
    (scan : BOScan Q e o R o n s) (hit : BOScan Q e o F o n v)
    (kv : am_mul Q e o k v x) : Box Q e o x s := by
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hn
  obtain ⟨u,read,uv⟩ := bwn_inverse_end w data ht nt hn nn cover hit
  refine bwn_inverse_remove w data hn hk ht nt e t R s u x (count_one w) (am_one_live w) am_one_left
    ?_ scan read (am_move w kv am_refl (am_rev uv) am_refl)
  intro i y hi ni lim iy
  obtain ⟨hy,get⟩ := prices i y hi ni lim iy
  exact ⟨hy,fun _ _ => get⟩

#print axioms bwn_inverse_remove
#print axioms bwn_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
