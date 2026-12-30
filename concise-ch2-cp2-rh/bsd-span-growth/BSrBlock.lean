import BSqReturn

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

/-- Two positions generate the same family after adjoining either one to C. -/
def BSrClass (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (u z : X) : Prop :=
  BUSpan Q e o A B C u z ∧ BUSpan Q e o A B C z u

/-- Each representative accounts for exactly d marks of R by mutual recovery
    over C. Every remaining mark belongs to the original list T. -/
def BSrBlocks (Q : X → X → Prop) (e o A B d : X) (C : X → Prop)
    (T I R : X → X → Prop) : Prop :=
  (∀ u v, I u v → R u v ∧ ¬ C u ∧
    ∃ L, BCuList Q e o A B d L ∧ ∀ z t, L z t ↔ R z t ∧ BSrClass Q e o A B C u z) ∧
  ∀ z t, R z t → T z t ∨ ∃ u v, I u v ∧ BSrClass Q e o A B C u z

/-- Merge two signed lists already separated by their first rows. -/
theorem bsr_join (w : rw_marked Q e o f M D P)
    (left : BCuList Q e o A B i R) (right : BCuList Q e o A B j T)
    (ij : IntrinsicSum Q i j k) (apart : ∀ a b, T a b → BVFresh Q R a) :
    ∃ S, BCuList Q e o A B k S ∧ ∀ a b, S a b ↔ R a b ∨ T a b := by
  refine right (fun j T => ∀ k, IntrinsicSum Q i j k → (∀ a b, T a b → BVFresh Q R a) →
    ∃ S, BCuList Q e o A B k S ∧ ∀ a b, S a b ↔ R a b ∨ T a b) ?_ ?_ k ij apart
  · intro j jo k ij _
    exact ⟨R,bcu_index w left ((rc_add_zero w jo).mp ij),
      fun _ _ => ⟨Or.inl,fun h => h.resolve_right (fun bad => bad)⟩⟩
  intro j l F x y prev jl pt fresh k il clean
  obtain ⟨r,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨S,path,eq⟩ := prev r ij (fun a b hit => clean a b (.inl hit))
  have new : BCuFresh Q S x y := by
    intro a b hit xa yb
    rcases (eq a b).mp hit with old|other
    · exact clean x y (.inr ⟨am_refl,am_refl⟩) a b old xa
    exact fresh a b other xa yb
  refine ⟨_,bcu_insert path ((rc_add_step w jl ij).mp il) pt new,?_⟩
  intro a b
  constructor
  · rintro (hit|last)
    · rcases (eq a b).mp hit with old|other
      · exact .inl old
      exact .inr (.inl other)
    exact .inr (.inr last)
  rintro (old|other|last)
  · exact .inl ((eq a b).mpr (.inl old))
  · exact .inl ((eq a b).mpr (.inr other))
  exact .inr last

/-- Retain the marked point and all third intersections through its opposite.
    The input list is copied once. The original members are counted separately. -/
theorem bsr_copy (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (poles : BUClosed Q e o A B E₀)
    (path : BCuList Q e o A B a T) (inside : ∀ u v, T u v → C u ∧ E₀ u)
    (pt : BUPoint Q e o A B x b) (px : E₀ x) (cx : ¬ C x)
    (ad : IntrinsicSum Q a e d) :
    ∃ L, BCuList Q e o A B d L ∧
      (∀ z t, L z t → E₀ z ∧ BSrClass Q e o A B C x z) ∧
      (∀ u v, SameRow Q u x → SameRow Q v b → L u v ∧
        ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y T z t → L z t) ∧
      ∀ y, IntrinsicSum Q y b o → ∀ z t, L z t →
        (SameRow Q z x ∧ SameRow Q t b) ∨ BCuSide Q e o A B x y T z t := by
  have grp := an_group w
  obtain ⟨y,by'⟩ := grp.reversible.onto b o
  have yb := an_swap w by'
  have fresh : BVFresh Q T x :=
    fun u v hit xu => cx (old.2.1 u x (inside u v hit).1 (am_rev xu))
  have seed := bcu_insert (bcu_empty am_refl) ((grp.reversible.toProbeSum.zero (ra_origin w) e).1)
    pt (fun _ _ bad => bad.elim)
  have avoid : ∀ u v z t m r, T u v → BCuChord Q e o A B x y u v z t m r →
      BCuFresh Q (BVInsert Q (fun _ _ => False) x b) z t := by
    intro u v z t m r hit chord
    rintro i j (bad|⟨ix,jb⟩) zi tj
    · exact bad.elim
    exact bcu_anchor w hA hB mask nh chord (fresh u v hit) yb (am_trans zi ix) (am_trans tj jb)
  obtain ⟨L,marks,eq⟩ := bcu_lift w hA hB mask nh (bcu_reverse w pt by')
    path seed (an_swap w ad) fresh avoid
  refine ⟨L,marks,?_,?_,?_⟩
  · intro z t hit
    rcases (eq z t).mp hit with (bad|⟨zx,_⟩)|⟨u,v,r,s,_,_,uv,chord,zr,_⟩
    · exact bad.elim
    · exact ⟨poles.2.1 x z px (am_rev zx),fun _ ok _ hx => ok.2.1 x z hx (am_rev zx),
        fun _ ok _ hz => ok.2.1 z x hz zx⟩
    obtain ⟨cu,pu⟩ := inside u v uv
    obtain ⟨xr,rx⟩ := bcu_span w cu chord
    have pr := poles.2.2 x u r px pu (bcu_lines w chord).1
    exact ⟨poles.2.1 r z pr (am_rev zr),
      fun H ok sub hx => ok.2.1 r z (xr H ok sub hx) (am_rev zr),
      fun H ok sub hz => rx H ok sub (ok.2.1 z r hz zr)⟩
  · intro u v ux vb
    refine ⟨(eq u v).mpr (.inl (.inr ⟨ux,vb⟩)),y,
      (ag_rows w am_refl (am_rev vb) am_refl).mp yb,?_⟩
    rintro z t ⟨i,j,r,s,m,l,ij,⟨p,other,last,rm,rl,uy,ij',rs,g,k,ui,gr,mm⟩,zr,ts⟩
    exact (eq z t).mpr (.inr ⟨i,j,r,s,m,l,ij,
      ⟨bcu_move w p ux am_refl,other,last,rm,rl,bcu_at_move w uy am_refl am_refl ux am_refl,
        ij',rs,g,k,(ag_rows w ux am_refl am_refl).mp ui,gr,mm⟩,zr,ts⟩)
  intro c cb z t hit
  rcases (eq z t).mp hit with (bad|last)|⟨i,j,r,s,m,l,ij,⟨p,q,a,rm,rl,xy,ij',rs,k,g,xi,kr,mm⟩,zr,ts⟩
  · exact bad.elim
  · exact .inl last
  have yc := grp.cancel by' (an_swap w cb) am_refl
  exact .inr ⟨i,j,r,s,m,l,ij,
    ⟨bcu_move w p am_refl yc,q,a,rm,rl,bcu_at_move w xy am_refl am_refl am_refl yc,
      ij',rs,k,g,xi,kr,mm⟩,zr,ts⟩

#print axioms BSrClass
#print axioms BSrBlocks
#print axioms bsr_join
#print axioms bsr_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
