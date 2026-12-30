import BNgSigned
import BNgLinear
import BNgPack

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

/-- Use the same three entries for both signs. The signed equality
    is a statement about every index, including multiples of p. -/
theorem bng_signs (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hb : rc_count Q e o b)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (bal : ∀ x y z u v r, F i x → F j y → F k z →
      am_mul Q e o l x u → am_mul Q e o b y v → IntrinsicSum Q u v r → IntrinsicSum Q r z o)
    (cost : BSmSize Q e o F i a)
    (ix : BNpPart Q e o F i i x) (jy : BNpPart Q e o F j j y) (kz : BNpPart Q e o F k k z)
    (ix' : BNpPart Q e o (BNpFlip Q o F) i i x₁)
    (jy' : BNpPart Q e o (BNpFlip Q o F) j j y₁)
    (kz' : BNpPart Q e o (BNpFlip Q o F) k k z₁) :
    (∃ A B C D, am_mul Q e o l x A ∧ am_mul Q e o b y B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q C z D ∧ Within Q e o a D) ∧
    (∃ A B C D, am_mul Q e o l x₁ A ∧ am_mul Q e o b y₁ B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q C z₁ D ∧ Within Q e o a D) := by
  obtain ⟨_,x',fx,sign⟩ := cost
  obtain ⟨y',fy⟩ := data.1 j hj nj
  obtain ⟨z',fz⟩ := data.1 k hk nk
  obtain ⟨u,lx,_⟩ := am_total w (cd_axis w hl) x'
  obtain ⟨v,by',_⟩ := am_total w (cd_axis w hb) y'
  obtain ⟨r,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact bng_signed w hl nl hb lx by' uv (bal _ _ _ _ _ _ fx fy fz lx by' uv) sign
    (bnp_count w ix) (bnp_count w jy) (bnp_count w kz)
    (bnp_count w ix') (bnp_count w jy') (bnp_count w kz')
    (bmag_parts w data hi ni fx ix ix').1 (bmag_parts w data hj nj fy jy jy').1
    (bmag_parts w data hk nk fz kz kz').1

/-- Both signs of the total at dn cover the earlier magnitude at n
    after multiplication by l+b+1. Use the lesser at the actual cut. -/
theorem bng_save (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pd : Within Q e o p d) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hb : rc_count Q e o b) (lb : IntrinsicSum Q l b r) (rs : IntrinsicSum Q r e s)
    (bal : ∀ i j k, rc_count Q e o i → ¬ SameRow Q i o → am_mul Q e o p i j →
      am_mul Q e o d i k → ∀ x y z u v r, G i x → G j y → G k z →
        am_mul Q e o l x u → am_mul Q e o b y v → IntrinsicSum Q u v r → IntrinsicSum Q r z o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (dn : am_mul Q e o d n m)
    (cost : BOTotal Q e o (BSmSize Q e o G) n x) (loss : BClLoss Q e o G m a y c)
    (sc : am_mul Q e o s c t) : Within Q e o x t := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have up := bmag_part_data w data
  have down := bmag_part_data w (bnp_flip w data)
  have hs := rc_succ (count_add w hl hb lb) rs
  have hm := count_mul w hd hn dn
  have nm := aq_live w dn nd nn
  obtain ⟨u,v,left,right,split⟩ := bng_lesser w hA hB mask path hm nm loss
  rcases split with ⟨_,uu⟩|⟨_,vv⟩
  · have hu := (biv_seen w left (fun _ _ _ _ _ scan =>
      (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1)).1
    obtain ⟨_,su,_⟩ := am_total w (cd_axis w hs) u
    refine within_trans w ?_ (be_mono w hs ⟨u,hu,uu⟩ su sc)
    refine bng_pack w (bmag_size_data w data) up (fun _ _ _ _ => bnp_count w)
      hp np hd nd pd hl hb lb rs ?_ hn nn dn cost left su
    intro i j k a x y z hi ni pi' di ia ix jy kz
    have hj := count_mul w hp hi pi'
    have nj := aq_live w pi' np ni
    have hk := count_mul w hd hi di
    have nk := aq_live w di nd ni
    obtain ⟨_,ix'⟩ := down.1 i hi ni
    obtain ⟨_,jy'⟩ := down.1 j hj nj
    obtain ⟨_,kz'⟩ := down.1 k hk nk
    exact (bng_signs w data hl nl hb hi ni hj nj hk nk (bal i j k hi ni pi' di) ia
      ix jy kz ix' jy' kz').1
  · have hv := (biv_seen w right (fun _ _ _ _ _ scan =>
      (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1)).1
    obtain ⟨_,sv,_⟩ := am_total w (cd_axis w hs) v
    refine within_trans w ?_ (be_mono w hs ⟨v,hv,vv⟩ sv sc)
    refine bng_pack w (bmag_size_data w data) down (fun _ _ _ _ => bnp_count w)
      hp np hd nd pd hl hb lb rs ?_ hn nn dn cost right sv
    intro i j k a x y z hi ni pi' di ia ix jy kz
    have hj := count_mul w hp hi pi'
    have nj := aq_live w pi' np ni
    have hk := count_mul w hd hi di
    have nk := aq_live w di nd ni
    obtain ⟨_,ix'⟩ := up.1 i hi ni
    obtain ⟨_,jy'⟩ := up.1 j hj nj
    obtain ⟨_,kz'⟩ := up.1 k hk nk
    exact (bng_signs w data hl nl hb hi ni hj nj hk nk (bal i j k hi ni pi' di) ia
      ix' jy' kz' ix jy kz).2

#print axioms bng_signs
#print axioms bng_save
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
