import BJtInduct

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

/-- Even when the input product is obtained by a different enumeration,
    every representative of its least required multiple gives this same test. -/
theorem bjt_fixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t) (prod : BIcProduct Q e o t j u)
    (meet : BJtMeet Q e o (BUCoeff Q e o A B h) u v) :
    (∀ i, rc_count Q e o i →
      (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i ↔
        BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
    BJtEstimate Q e o d s j v (BUCoeff Q e o A B h) := by
  obtain ⟨z,least,test,bound⟩ := bjt_induct w hA hB mask hd ds gap prod
  have vz := bjt_unique w meet least
  have data := (bu_reading w hA hB mask).1
  have left := bfs_keep w data (bic_test w meet.1)
  have right := bfs_keep w data (bic_test w least.1)
  have same : BOAgree Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h))
      (BFsKeep Q o (CountDvd Q e o z) (BUCoeff Q e o A B h)) := by
    intro n x y hn nn l r
    refine right.2.2 n n x y hn nn am_refl ?_ r
    rcases l with ⟨vn,orig⟩|⟨nv,xo⟩
    · exact .inl ⟨cd_move w vn vz am_refl,orig⟩
    exact .inr ⟨fun zn => nv (cd_move w zn (am_rev vz) am_refl),xo⟩
  constructor
  · intro i hi
    obtain ⟨I,path⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o z) (BUCoeff Q e o A B h)) hi
    exact (bo_replace w left right same path am_refl).trans ((bo_replace w right right
      (fun n _ _ hn nn => right.2.2 n n _ _ hn nn am_refl) path am_refl).symm.trans (test i hi))
  intro i G path k r m hk hr hm early x y a b c H n u' sx dy xk yr vm more hn nc read
  obtain ⟨I,part⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o z) (BUCoeff Q e o A B h))
    (bo_layer w data path).1
  obtain ⟨u'',read'⟩ := bo_exists w (bo_sum_data w (bo_layer w right part).2) (rc_null am_refl) hn
  have eq := bic_same w left right same more part read read'
  obtain ⟨l,q,g,au,sq,bq,box⟩ := bound i G path k r m hk hr hm early x y a b c I n u''
    sx dy xk yr (am_move w vm vz am_refl am_refl) part hn nc read'
  exact ⟨l,q,g,am_move w au am_refl (am_rev eq) am_refl,sq,bq,box⟩

#print axioms bjt_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
