import BSrBlock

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

/-- Rebuild the union in representative order. Two intersecting blocks
    would let their representatives recover one another over C. -/
theorem bsr_union (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C)
    (path : BCuList Q e o A B a T) (inside : ∀ u v, T u v → C u)
    (ad : IntrinsicSum Q a e d)
    (reps : BVList Q e o A B k I) (order : BPoOrder Q e o A B C I)
    (kb : IntrinsicSum Q k e b)
    (pieces : ∀ u v, I u v → R u v ∧ ¬ C u ∧
      ∃ L, BCuList Q e o A B d L ∧ ∀ z t, L z t ↔ R z t ∧ BSrClass Q e o A B C u z) :
    ∃ S s n, BCuList Q e o A B s S ∧ IntrinsicSum Q s e n ∧
      rc_count Q e o b ∧ am_mul Q e o b d n ∧
      ∀ z t, S z t ↔ T z t ∨ (R z t ∧ ∃ u v, I u v ∧ BSrClass Q e o A B C u z) := by
  have grp := an_group w
  have hd := rc_succ (bsg_length path) ad
  refine reps (fun i F => ∀ b, IntrinsicSum Q i e b → BPoOrder Q e o A B C F →
    (∀ u v, F u v → R u v ∧ ¬ C u ∧
      ∃ L, BCuList Q e o A B d L ∧ ∀ z t, L z t ↔ R z t ∧ BSrClass Q e o A B C u z) →
    ∃ S s n, BCuList Q e o A B s S ∧ IntrinsicSum Q s e n ∧
      rc_count Q e o b ∧ am_mul Q e o b d n ∧
      ∀ z t, S z t ↔ T z t ∨ (R z t ∧ ∃ u v, F u v ∧ BSrClass Q e o A B C u z))
    ?_ ?_ b kb order pieces
  · intro i io b ib _ _
    have eb := (rc_add_zero w io).mp (an_swap w ib)
    refine ⟨T,a,d,path,ad,rc_succ (rc_null io) ib,
      am_move w am_one_left eb am_refl am_refl,?_⟩
    intro z t
    refine ⟨Or.inl,?_⟩
    rintro (hit|⟨_,_,_,bad,_⟩)
    · exact hit
    exact bad.elim
  intro i j F x y ih ij _ fresh b jb sep parts
  obtain ⟨U,r,m,list,rm,hj,jm,sub⟩ := ih j ij
    (fun u v z t uv zt => sep u v z t (.inl uv) (.inl zt))
    (fun u v uv => parts u v (.inl uv))
  obtain ⟨_,cx,L,copy,cls⟩ := parts x y (.inr ⟨am_refl,am_refl⟩)
  have apart : ∀ z t, L z t → BVFresh Q U z := by
    intro z t hit p q pq zp
    obtain ⟨_,xz,zx⟩ := (cls z t).mp hit
    rcases (sub p q).mp pq with base|⟨_,u,v,uv,up,pu⟩
    · exact cx (zx C old (fun _ c => c) (old.2.1 p z (inside p q base) (am_rev zp)))
    exact sep x y u v (.inr ⟨am_refl,am_refl⟩) (.inl uv) (fresh u v uv)
      ⟨fun H ok inc hx => pu H ok inc (ok.2.1 z p (xz H ok inc hx) zp),
       fun H ok inc hu => zx H ok inc (ok.2.1 p z (up H ok inc hu) (am_rev zp))⟩
  obtain ⟨s,rd⟩ := grp.reversible.toProbeSum.total r d
  obtain ⟨S,all,eq⟩ := bsr_join w list copy rd apart
  have hb := rc_succ hj jb
  obtain ⟨n,_,bn⟩ := cd_mul w hb hd
  have mn := ad_right w grp jb jm am_one_left bn
  have sn := (rc_add_step w rm (an_swap w rd)).mp (an_swap w mn)
  refine ⟨S,s,n,all,sn,hb,bn,?_⟩
  intro z t
  constructor
  · intro hit
    rcases (eq z t).mp hit with earlier|last
    · rcases (sub z t).mp earlier with base|⟨rz,u,v,uv,uz⟩
      · exact .inl base
      exact .inr ⟨rz,u,v,.inl uv,uz⟩
    obtain ⟨rz,xz⟩ := (cls z t).mp last
    exact .inr ⟨rz,x,y,.inr ⟨am_refl,am_refl⟩,xz⟩
  rintro (base|⟨rz,u,v,uv,uz⟩)
  · exact (eq z t).mpr (.inl ((sub z t).mpr (.inl base)))
  rcases uv with earlier|⟨ux,_⟩
  · exact (eq z t).mpr (.inl ((sub z t).mpr (.inr ⟨rz,u,v,earlier,uz⟩)))
  exact (eq z t).mpr (.inr ((cls z t).mpr ⟨rz,
    fun H ok inc hx => uz.1 H ok inc (ok.2.1 x u hx (am_rev ux)),
    fun H ok inc hz => ok.2.1 u x (uz.2 H ok inc hz) ux⟩))

/-- At one prime large enough for both signed lists, identical marks
    give the same remaining scan and hence the same removed count. -/
theorem bsr_same_length (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (left : BCuList Q e o A B i S) (im : IntrinsicSum Q i e m)
    (right : BCuList Q e o A B s R) (sn : IntrinsicSum Q s e n)
    (eq : ∀ u v, S u v ↔ R u v) : SameRow Q m n := by
  obtain ⟨p,_,hp,_,⟨l,c,r,J,pl,first,one,cm⟩,q,a,t,N,pq,last,two,an⟩ :=
    bv_witness w (bv_join w (bcu_loss_count w hA hB left im) (bcu_loss_count w hA hB right sn))
  have scan : BARead Q e o A B p R c r := by
    refine ⟨l,pl,bv_scan first ?_⟩
    intro z
    constructor
    · rintro ⟨hit,no⟩
      exact ⟨hit,fun ⟨u,v,uv,cell⟩ => no ⟨u,v,(eq u v).mpr uv,cell⟩⟩
    rintro ⟨hit,no⟩
    exact ⟨hit,fun ⟨u,v,uv,cell⟩ => no ⟨u,v,(eq u v).mp uv,cell⟩⟩
  have finalRead : BARead Q e o A B p R a t := ⟨q,pq,last⟩
  have ca := (ba_single w scan finalRead).1
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  have same := am_trans (am_rev (unique p J am_refl one)) (unique p N am_refl two)
  exact (an_group w).cancel ((ag_rows w ca am_refl am_refl).mp cm) an same

/-- The partition itself forces the product for every presentation
    of the target list, including the empty choice on each side. -/
theorem bsr_size (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (old : BUClosed Q e o A B C)
    (path : BCuList Q e o A B a T) (inside : ∀ u v, T u v → C u)
    (ad : IntrinsicSum Q a e d)
    (reps : BVList Q e o A B k I) (order : BPoOrder Q e o A B C I)
    (kb : IntrinsicSum Q k e b) (target : BCuList Q e o A B s R)
    (sn : IntrinsicSum Q s e n) (prior : ∀ u v, T u v → R u v)
    (blocks : BSrBlocks Q e o A B d C T I R) : am_mul Q e o b d n := by
  obtain ⟨S,i,m,left,im,_,prod,union⟩ := bsr_union w old path inside ad reps order kb blocks.1
  refine am_move w prod am_refl am_refl (bsr_same_length w hA hB left im target sn ?_)
  intro u v
  constructor
  · intro hit
    rcases (union u v).mp hit with base|⟨mark,_⟩
    · exact prior u v base
    exact mark
  intro mark
  rcases blocks.2 u v mark with base|cls
  · exact (union u v).mpr (.inl base)
  exact (union u v).mpr (.inr ⟨mark,cls⟩)

#print axioms bsr_union
#print axioms bsr_same_length
#print axioms bsr_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
