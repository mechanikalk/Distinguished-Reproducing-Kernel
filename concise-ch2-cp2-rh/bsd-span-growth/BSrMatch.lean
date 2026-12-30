import BSrBuild
import BSrGrid
import BSrShift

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

/-- The level count i is read from the walk. The two numbers used in
    the rate come from the grids. No pass or fading test occurs here. -/
def BSrMeasure (Q : X → X → Prop) (e o A B t m a b i : X)
    (C : X → Prop) (p q c : X) : Prop :=
  ∃ s r T U x y v u, BSrWalk Q e o A B t m i C s r T U ∧ BSrGrid Q e o A B T U x y ∧
    am_mul Q e o x a v ∧ am_mul Q e o y b u ∧ am_mul Q e o m v p ∧ am_mul Q e o t u q ∧
    IntrinsicSum Q p c o

theorem bsr_measure (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ke : ¬ SameRow Q k e)
    (kt : IntrinsicSum Q k e t) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (le : Within Q e o m t) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (chain : BUChain Q e o A B i C) :
    ∃ p q c, BSrMeasure Q e o A B t m a b i C p q c := by
  have ht := rc_succ hk kt
  obtain ⟨s,r,T,U,walk⟩ := bsr_build w hA hB mask nh hk nk ke kt hm nm le chain
  obtain ⟨_,big,small,_,_,powers⟩ := bsr_count w hA hB ht hm walk
  obtain ⟨x,sx⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨y,ry⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨tx,my⟩ := powers x y sx ry
  obtain ⟨v,hv,xa⟩ := cd_mul w (bmo_count w ht tx) ha
  obtain ⟨u,hu,yb⟩ := cd_mul w (bmo_count w hm my) hb
  obtain ⟨p,_,mv⟩ := cd_mul w hm hv
  obtain ⟨q,_,tu⟩ := cd_mul w ht hu
  obtain ⟨c,pc⟩ := (an_group w).reversible.onto p o
  exact ⟨p,q,c,s,r,T,U,x,y,v,u,walk,bsr_grid w hA hB big small sx ry,xa,yb,mv,tu,pc⟩

/-- Every choice of centers and both independently measured losses
    give the same test, even when the two indices are unrelated. -/
theorem bsr_decide (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (lt : Smaller Q e o m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (measure : BSrMeasure Q e o A B t m a b i C p q c)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l G) (lj : IntrinsicSum Q l e j) :
    BUChain Q e o A B i C ∧
    (BGeRead Q e o (BFsInside Q e o t) G p q ↔ SameRow Q i j) ∧
    (BGeRead Q e o (BFsInside Q e o t) G p q ∧
      BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q ↔
        SameRow Q i j ∧ BOFades Q e o (BUCoeff Q e o A B h) j) := by
  obtain ⟨_,_,_,_,_,_,_,_,walk,grid,xa,yb,mv,tu,pc⟩ := measure
  obtain ⟨chain,tx,my⟩ := bsr_read w hA hB ht (bge_scan w ht nt scan).1 walk grid
  exact ⟨chain,bsr_joint w hA hB mask ht nt scan lt ha na hb nb rate tx my xa yb mv tu pc path lj⟩

/-- Leave the length of the point sequence unspecified. Its value
    is forced by the reading on the supported indices. -/
theorem bsr_match (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ke : ¬ SameRow Q k e)
    (kt : IntrinsicSum Q k e t)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (lt : Smaller Q e o m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l G) (lj : IntrinsicSum Q l e j) :
    ((∃ i C p q c, BSrMeasure Q e o A B t m a b i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q) ↔ BUIndependent Q e o A B j) ∧
    ((∃ i C p q c, BSrMeasure Q e o A B t m a b i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q ∧
      BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q) ↔
        BUIndependent Q e o A B j ∧ BOFades Q e o (BUCoeff Q e o A B h) j) := by
  have ht := rc_succ hk kt
  have nt := roc_live w hk kt
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  have le : Within Q e o m t := by
    obtain ⟨d,hd,_,md⟩ := lt
    exact ⟨d,hd,md⟩
  constructor
  · constructor
    · rintro ⟨_,_,_,_,_,measure,hit⟩
      obtain ⟨chain,test,_⟩ := bsr_decide w hA hB mask ht nt scan lt ha na hb nb rate measure path lj
      exact ⟨_,bu_index w chain (test.mp hit)⟩
    rintro ⟨C,chain⟩
    obtain ⟨p,q,c,measure⟩ := bsr_measure w hA hB mask nh hk nk ke kt hm nm le ha hb chain
    exact ⟨j,C,p,q,c,measure,
      (bsr_decide w hA hB mask ht nt scan lt ha na hb nb rate measure path lj).2.1.mpr am_refl⟩
  constructor
  · rintro ⟨_,_,_,_,_,measure,both⟩
    obtain ⟨chain,_,test⟩ := bsr_decide w hA hB mask ht nt scan lt ha na hb nb rate measure path lj
    obtain ⟨ij,fade⟩ := test.mp both
    exact ⟨⟨_,bu_index w chain ij⟩,fade⟩
  rintro ⟨⟨C,chain⟩,fade⟩
  obtain ⟨p,q,c,measure⟩ := bsr_measure w hA hB mask nh hk nk ke kt hm nm le ha hb chain
  exact ⟨j,C,p,q,c,measure,
    (bsr_decide w hA hB mask ht nt scan lt ha na hb nb rate measure path lj).2.2.mpr ⟨am_refl,fade⟩⟩

#print axioms BSrMeasure
#print axioms bsr_measure
#print axioms bsr_decide
#print axioms bsr_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
