import BZbTogether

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

/-- Change just the last member of a nonempty pick. On every prime
    dividing t, the new pick occupies exactly the cells of its prefix. -/
theorem bzb_pole_pick (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (second : BVPick Q e o A B j H' R) (nj : ¬ SameRow Q j o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ U J l H, BYySub Q e o A B j H' R U J ∧
      IntrinsicSum Q l e j ∧ BCuList Q e o A B l H ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
        ∀ s, BVMarked Q e o p J s ↔ BVMarked Q e o p H s := by
  refine (second (fun n D' S => BVPick Q e o A B n D' S ∧
    (¬ SameRow Q n o → ∃ U J l H, BYySub Q e o A B n D' S U J ∧
      IntrinsicSum Q l e n ∧ BCuList Q e o A B l H ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
        ∀ s, BVMarked Q e o p J s ↔ BVMarked Q e o p H s)) ?_ ?_).2 nj
  · exact fun n no => ⟨fun _ start _ => start n no,fun nn => (nn no).elim⟩
  rintro l n C H x y ⟨old,_⟩ ln point free
  refine ⟨fun W start step => step l n C H x y (old W start step) ln point free,?_⟩
  intro _
  have closed := (bu_closed w (bv_forget w old).1).2
  obtain ⟨z,⟨b,pt⟩,poles,xz,fz⟩ :=
    bsim_meet w hA hB mask nh closed ht nt x ⟨y,point⟩ free
  refine ⟨BUSpan Q e o A B C z,BVInsert Q H z b,l,H,?_,ln,bsg_marks w old,?_⟩
  · refine ⟨fun W start step => step l n C H z b (old W start step) ln pt fz,
      fun _ => bu_nested xz,z,b,?_⟩
    rintro a c (earlier|last)
    · exact .inl (.inl earlier)
    exact .inr last
  intro p hp divides s
  have absent : ¬ BVCell Q e o p z b s := by
    rintro ⟨_,_,⟨_,_,div⟩,_,_,_,bc⟩
    exact bsim_pole w hp hA hB pt (poles p hp divides) (blf_clear w hp div.1 bc)
  exact ⟨fun mark => ((blf_mark w).mp mark).resolve_right absent,
    fun mark => (blf_mark w).mpr (.inl mark)⟩

/-- The first list stays fixed. Even when there are collisions, the
    union scan still has the reading of the two shorter lists together. -/
theorem bzb_pole_read
    (un : ∀ x y, I x y ↔ F x y ∨ H x y)
    (same : ∀ s, BVMarked Q e o p R s ↔ BVMarked Q e o p H s)
    (read : BARead Q e o A B p I c d) :
    BARead Q e o A B p (fun x y => F x y ∨ R x y) c d := by
  obtain ⟨m,pp,scan⟩ := read
  refine ⟨m,pp,bv_scan scan ?_⟩
  intro s
  constructor
  · rintro ⟨hit,miss⟩
    refine ⟨hit,?_⟩
    rintro ⟨x,y,(fxy|rxy),cell⟩
    · exact miss ⟨x,y,(un x y).mpr (.inl fxy),cell⟩
    obtain ⟨a,b,hab,other⟩ := (same s).mp ⟨x,y,rxy,cell⟩
    exact miss ⟨a,b,(un a b).mpr (.inr hab),other⟩
  rintro ⟨hit,miss⟩
  refine ⟨hit,?_⟩
  rintro ⟨x,y,ixy,cell⟩
  rcases (un x y).mp ixy with fxy|hxy
  · exact miss ⟨x,y,.inl fxy,cell⟩
  obtain ⟨a,b,rab,other⟩ := (same s).mpr ⟨x,y,hxy,cell⟩
  exact miss ⟨a,b,.inr rab,other⟩

/-- Any prescribed finite collection of primes can be forced into
    the exceptional support by a single allowed replacement. -/
theorem bzb_pole (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' R)
    (nj : ¬ SameRow Q j o) (sum : IntrinsicSum Q i j k)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ U J, BYySub Q e o A B j H' R U J ∧
      ∀ r, rc_count Q e o r → BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G →
        ∀ p, CountPrime Q e o p → CountDvd Q e o p t → CountDvd Q e o p r := by
  obtain ⟨U,J,l,H,sub,lj,short,same⟩ := bzb_pole_pick w hA hB mask nh second nj ht nt
  refine ⟨U,J,sub,?_⟩
  intro r hr marks p hp divides
  refine (cd_decide w hp.1 hr).resolve_right ?_
  intro skip
  obtain ⟨keep,c,d,a,obs,pa,cp,_⟩ := marks p hp skip
  have hit : BYyHit Q e o A B p k (fun x y => F x y ∨ J x y) G :=
    (bzb_cells w hA hB mask path hp keep).mpr ⟨c,d,a,obs,pa,cp⟩
  have grp := an_group w
  obtain ⟨v,il⟩ := grp.reversible.toProbeSum.total i l
  obtain ⟨s,q,I,_,all,both,un,_,sq,_⟩ := byy_pair w (bsg_marks w first) short il
  obtain ⟨_,_,_,_,_,base,read,_,⟨m,hm,ms⟩,drop⟩ := byy_short w hA hB hp all
  have actual := bzb_pole_read un (same p hp divides) read
  obtain ⟨hk,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have ck := (byy_local w data unit hp hk base actual).mp hit
  have mk := grp.cancel drop ck am_refl
  have ks : Within Q e o k s := ⟨m,hm,(ag_rows w mk am_refl am_refl).mp ms⟩
  exact read_no_back w ⟨e,count_one w,am_one_live w,bp_sum w il sum lj⟩
    (within_trans w ks ⟨q,bsg_length both,sq⟩)

#print axioms bzb_pole_pick
#print axioms bzb_pole_read
#print axioms bzb_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
