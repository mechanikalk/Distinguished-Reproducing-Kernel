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
variable {E₀ : X → Prop}

/-- Adding one class preserves all earlier classes, provided the new
    center cannot be recovered mutually with any earlier mark over C. -/
theorem bsr_partition
    (old : BUClosed Q e o A B C) (cx : ¬ C x)
    (apart : ∀ u v, R u v → ¬ BSrClass Q e o A B C x u)
    (blocks : BSrBlocks Q e o A B d C T I R)
    (copy : BCuList Q e o A B d F)
    (same : ∀ u v, F u v → BSrClass Q e o A B C x u)
    (seed : ∀ u v, SameRow Q u x → SameRow Q v b → F u v)
    (eq : ∀ u v, S u v ↔ R u v ∨ F u v) :
    BSrBlocks Q e o A B d C T (BVInsert Q I x b) S := by
  constructor
  · rintro u v (hit|⟨ux,vb⟩)
    · obtain ⟨ru,cu,L,list,exactly⟩ := blocks.1 u v hit
      refine ⟨(eq u v).mpr (.inl ru),cu,L,list,?_⟩
      intro a c
      constructor
      · intro ac
        obtain ⟨old',ua⟩ := (exactly a c).mp ac
        exact ⟨(eq a c).mpr (.inl old'),ua⟩
      rintro ⟨ac,ua⟩
      rcases (eq a c).mp ac with r|f'
      · exact (exactly a c).mpr ⟨r,ua⟩
      obtain ⟨xa,ax⟩ := same a c f'
      exact (apart u v ru ⟨bu_nested xa ua.2,bu_nested ua.1 ax⟩).elim
    refine ⟨(eq u v).mpr (.inr (seed u v ux vb)),
      fun cu => cx (old.2.1 u x cu ux),F,copy,?_⟩
    intro a c
    constructor
    · intro ac
      obtain ⟨xa,ax⟩ := same a c ac
      exact ⟨(eq a c).mpr (.inr ac),
        fun H ok inc hu => xa H ok inc (ok.2.1 u x hu ux),
        fun H ok inc ha => ok.2.1 x u (ax H ok inc ha) (am_rev ux)⟩
    rintro ⟨ac,ua⟩
    rcases (eq a c).mp ac with r|f'
    · exact (apart a c r
        ⟨fun H ok inc hx => ua.1 H ok inc (ok.2.1 x u hx (am_rev ux)),
        fun H ok inc ha => ok.2.1 u x (ua.2 H ok inc ha) ux⟩).elim
    exact f'
  intro a c hit
  rcases (eq a c).mp hit with r|f'
  · rcases blocks.2 a c r with t|⟨u,v,uv,ua⟩
    · exact .inl t
    exact .inr ⟨u,v,.inl uv,ua⟩
  exact .inr ⟨x,b,.inr ⟨am_refl,am_refl⟩,same a c f'⟩

theorem bsr_some (reps : BVList Q e o A B k I) (nk : ¬ SameRow Q k o) :
    ∃ p q, I p q := by
  refine reps (fun i F => ¬ SameRow Q i o → ∃ p q, F p q) ?_ ?_ nk
  · exact fun _ io ne => (ne io).elim
  exact fun _ _ _ x y _ _ _ _ _ => ⟨x,y,.inr ⟨am_refl,am_refl⟩⟩

/-- Copy one fixed list in C at k distinct relative spans inside C[x].
    Counting the empty choice, the new size is (k+1)(a+1). Each copy
    contains the new representative and all opposite secant outputs. -/
theorem bsr_grow (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (poles : BUClosed Q e o A B E₀)
    (supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ z, E₀ z ∧ BUSpan Q e o A B C u z ∧ BUFree Q e o A B C z)
    (path : BCuList Q e o A B a T) (inside : ∀ u v, T u v → C u ∧ E₀ u)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) (hk : rc_count Q e o k)
    (kb : IntrinsicSum Q k e b) (ad : IntrinsicSum Q a e d) (bn : am_mul Q e o b d n) :
    ∃ I R s, BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
      BCuList Q e o A B s R ∧ IntrinsicSum Q s e n ∧
      (∀ u v, T u v → R u v) ∧ (∀ u v, R u v → BUSpan Q e o A B C x u ∧ E₀ u) ∧
      BSrBlocks Q e o A B d C T I R ∧
      (¬ SameRow Q k o → ¬ SameRow Q k e →
        ∃ u v p q, I u v ∧ I p q ∧ ¬ SameRow Q u p ∧ BUSpan Q e o A B C u p) ∧
      ∀ u v, I u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y T z t → R z t := by
  have grp := an_group w
  have hd := rc_succ (bsg_length path) ad
  refine rc_induct hk (fun k => ∀ x b n, BULive Q e o A B x → BUFree Q e o A B C x →
    IntrinsicSum Q k e b → am_mul Q e o b d n →
    ∃ I R s, BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
      BCuList Q e o A B s R ∧ IntrinsicSum Q s e n ∧
      (∀ u v, T u v → R u v) ∧ (∀ u v, R u v → BUSpan Q e o A B C x u ∧ E₀ u) ∧
      BSrBlocks Q e o A B d C T I R ∧
      (¬ SameRow Q k o → ¬ SameRow Q k e →
        ∃ u v p q, I u v ∧ I p q ∧ ¬ SameRow Q u p ∧ BUSpan Q e o A B C u p) ∧
      ∀ u v, I u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y T z t → R z t)
    ?_ ?_ x b n pt free kb bn
  · intro i io _ b n _ _ ib bn
    have eb := (rc_add_zero w io).mp (an_swap w ib)
    have dn := am_congr w (show am_mul Q e o e d d from am_one_left) bn eb am_refl
    exact ⟨fun _ _ => False,T,a,bv_empty io,fun _ _ _ _ bad => bad.elim,path,
      (ag_rows w am_refl am_refl dn).mp ad,fun _ _ hit => hit,
      fun u v hit => ⟨bu_old (inside u v hit).1,(inside u v hit).2⟩,
      ⟨fun _ _ bad => bad.elim,fun _ _ hit => .inl hit⟩,fun ne _ => (ne io).elim,fun _ _ bad => bad.elim⟩
  intro i j hi ih ij x b n live fresh jb bn
  obtain ⟨u,pu,xu,fu⟩ := supply x live fresh
  obtain ⟨z,uz,miss,no⟩ := fu.2 u bu_seed fu.1
  have lu := poles.1 u pu
  have lz := (bu_span w old lu).1 z uz
  have inner := bu_span w old lz
  obtain ⟨m,_,jm⟩ := cd_mul w (rc_succ hi ij) hd
  obtain ⟨I,R,s,marks,order,list,sm,keep,sub,blocks,_,sides⟩ :=
    ih z j m lz (bu_replace fu uz miss) ij jm
  have prior : ∀ p q, I p q → BUSpan Q e o A B C z p :=
    fun p q hit => (sub p q (blocks.1 p q hit).1).1
  have apart : BVFresh Q I u :=
    fun p q hit up => no (inner.2.1 p u (prior p q hit) (am_rev up))
  obtain ⟨v,point⟩ := lu
  obtain ⟨L,copy,cls,seed,_⟩ := bsr_copy w hA hB mask nh old poles path inside point pu fu.1 ad
  have away : ∀ p q, L p q → BVFresh Q R p := by
    intro p q hit r t rt pr
    exact no (bu_nested (inner.2.1 r p (sub r t rt).1 (am_rev pr)) (cls p q hit).2.2)
  obtain ⟨r,sd⟩ := grp.reversible.toProbeSum.total s d
  obtain ⟨S,all,eq⟩ := bsr_join w list copy sd away
  have md := ad_right w grp jb jm am_one_left bn
  have rn := (rc_add_step w sm (an_swap w sd)).mp (an_swap w md)
  refine ⟨_,S,r,bv_insert marks ij point apart,bpo_insert w old lz order prior no,all,rn,
    fun p q hit => (eq p q).mpr (.inl (keep p q hit)),?_,
    bsr_partition old fu.1 (fun p q hit up => no (bu_nested (sub p q hit).1 up.2))
      blocks copy
      (fun p q hit => (cls p q hit).2) (fun p q pu qv => (seed p q pu qv).1) eq,?_,?_⟩
  · intro p q hit
    rcases (eq p q).mp hit with early|last
    · exact ⟨bu_nested xu (bu_nested uz (sub p q early).1),(sub p q early).2⟩
    exact ⟨bu_nested xu (cls p q last).2.1,(cls p q last).1⟩
  · intro _ ne
    have ni : ¬ SameRow Q i o := fun io => ne (am_rev ((rc_add_zero w io).mp (an_swap w ij)))
    obtain ⟨p,q,hit⟩ := bsr_some marks ni
    exact ⟨u,v,p,q,.inr ⟨am_refl,am_refl⟩,.inl hit,apart p q hit,bu_nested uz (prior p q hit)⟩
  rintro p q (hit|⟨pu,qv⟩)
  · obtain ⟨y,yq,side⟩ := sides p q hit
    exact ⟨y,yq,fun z t st => (eq z t).mpr (.inl (side z t st))⟩
  obtain ⟨y,yq,side⟩ := (seed p q pu qv).2
  exact ⟨y,yq,fun z t st => (eq z t).mpr (.inr (side z t st))⟩

#print axioms bsr_partition
#print axioms bsr_some
#print axioms bsr_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
