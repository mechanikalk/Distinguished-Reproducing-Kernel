import AbcOddReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Agreement of the index forces agreement of the exponent, the
    predecessor, the height and the odd component, all by rows. -/
theorem abc_odd_unique (w : rw_marked Q e o f M D P) {E N I U B C V : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (nE : ¬ SameRow Q E o)
    (one : AbcOddPart Q e o d E N i u b c v)
    (other : AbcOddPart Q e o d E N I U B C V) (same : SameRow Q i I) :
    SameRow Q u U ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q v V := by
  obtain ⟨du,nc,_,_,_,eb,g,eu,gv⟩ := one
  obtain ⟨dU,nC,_,_,_,eB,G,eU,gV⟩ := other
  have uU := rpow_congr w du dU am_refl same
  have cC := rpow_congr w nc nC am_refl uU
  have bB := rc_injective w (an_swap w eb) (an_swap w eB) cC
  have gG := am_congr w eu eU am_refl uU
  have ng := aq_live w eu nE (abc_power_live w hd nd du)
  exact ⟨uU,bB,cC,(am_cancel w ng gv (am_move w gV (am_rev gG) am_refl am_refl)).mpr bB⟩

/-- All choices of the constants and the forward multipliers precede
    the iteration. The reverse implication retains its original index. -/
def AbcChainLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ d t h E N m, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
    am_mul Q e o d d h ∧ am_mul Q e o d h E ∧ am_mul Q e o t t N ∧ am_mul Q e o d t m ∧
    (∀ k, rc_count Q e o k → ∃ K C, IntrinsicSum Q k k K ∧
      rc_count Q e o C ∧ (¬ SameRow Q C o) ∧ AbcOddTransfer Q e o d E N k K C ∧
      ∀ D', rc_count Q e o D' → (¬ SameRow Q D' o) →
        ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
          ∀ i u b c v s j n r p q, AbcOddPart Q e o d E N i u b c v →
            AbcRadical Q e o v s → CountLength Q e o s j → Within Q e o i j →
            AbcPoint Q e o e b c n r → CountDvd Q e o s r →
            rpow_at Q e o D' j p → am_mul Q e o p s q → Within Q e o v q →
            AbcEstimate Q e o c r k T) ∧
    ∀ i, rc_count Q e o i → ∃ u b c v s j n r,
      AbcOddPart Q e o d E N i u b c v ∧ AbcRadical Q e o v s ∧
      CountLength Q e o s j ∧ Within Q e o i j ∧ AbcPoint Q e o e b c n r ∧
      CountDvd Q e o s r ∧ (∀ y, am_mul Q e o m s y → CountDvd Q e o r y) ∧
      (∀ I U B C V, AbcOddPart Q e o d E N I U B C V → SameRow Q i I →
        SameRow Q u U ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q v V) ∧
      (∀ L a z, rc_count Q e o L → am_mul Q e o L m a → Within Q e o a i →
        am_mul Q e o L r z → Smaller Q e o z c) ∧
      (∀ a, am_mul Q e o N m a → Within Q e o a i → ∃ y, am_mul Q e o r r y ∧
        ∀ A B C, AbcImage Q e o e A → AbcImage Q e o b B → AbcImage Q e o c C →
          AbcReaches Q e o e b A B C r ∧
          (∀ g, rc_count Q e o g → (¬ SameRow Q g o) →
            AbcAccept Q e o e b A B C y g → Smaller Q e o r g) ∧
          ∀ k, rc_count Q e o k → Within Q e o d k → AbcOutsideAt Q e o e b A B C k y) ∧
      ∀ k l x H T, IntrinsicSum Q k e l → rpow_at Q e o m l x →
        rc_count Q e o H → am_mul Q e o H x T →
        AbcEstimate Q e o c r k H → AbcEstimate Q e o v s k T

theorem abc_chain_laws (w : rw_marked Q e o f M D P) : AbcChainLaws Q e o := by
  obtain ⟨d,t,_,two,three,_,pd,pt,_⟩ := abc_support_example w
  have hd := pd.1
  have nd := pd.2.1
  obtain ⟨h,hh,dd⟩ := cd_mul w hd hd
  obtain ⟨E,hE,dh⟩ := cd_mul w hd hh
  obtain ⟨N,_,tt⟩ := cd_mul w pt.1 pt.1
  obtain ⟨m,hm,dt⟩ := cd_mul w hd pt.1
  have nE := aq_live w dh nd (aq_live w dd nd nd)
  have nm := aq_live w dt nd pt.2.1
  refine ⟨d,t,h,E,N,m,two,three,dd,dh,tt,dt,?_,?_⟩
  · intro k hk
    obtain ⟨K,kK⟩ := (an_group w).reversible.toProbeSum.total k k
    obtain ⟨C,hC,nC,all⟩ := abc_odd_transfer (N := N) w two hE nE hk kK
    refine ⟨K,C,kK,hC,nC,all,?_⟩
    intro D' hD nD
    obtain ⟨H,hH,nH,lim⟩ := abc_per_prime w hD nD (count_add w hk hk kK)
    obtain ⟨T,hT,CH⟩ := cd_mul w hC hH
    refine ⟨T,hT,aq_live w CH nC nH,?_⟩
    intro i u b c v s j n r p q part vs len ij point sr dp ps vq
    have hv := part.2.2.1
    have hq := count_mul w (abc_power_count w hD dp) vs.1 ps
    have estimate := lim v s j p q hv part.2.2.2.1 vs len dp ps
    exact all i u b c v s j n r part vs len ij point sr H T hH nH CH
      (abc_estimate_lower w hv hq vq estimate)
  intro i hi
  obtain ⟨u,b,c,v,s,j,part,_,rad,len,ij⟩ := abc_chain_length w two three dd dh tt hi
  obtain ⟨n,r,point,sr,div⟩ := abc_odd_point w two three dd dh tt dt part rad
  refine ⟨u,b,c,v,s,j,n,r,part,rad,len,ij,point,sr,div,
    fun _ _ _ _ _ => abc_odd_unique w hd nd nE part,
    fun _ _ _ => abc_chain_large w two hE hm nm part point rad div,?_,
    fun _ _ _ _ _ => abc_odd_reverse w hd hE hm nm part point rad div⟩
  intro a Nm ai
  have hN := count_mul w pt.1 pt.1 tt
  obtain ⟨_,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨y,_,rr⟩ := cd_mul w hr hr
  obtain ⟨z,_,Nr⟩ := cd_mul w hN hr
  have zc := abc_chain_large w two hE hm nm part point rad div hN Nm ai Nr
  refine ⟨y,rr,abc_face_test w two three point ?_ tt Nr zc rr⟩
  intro p hp pc
  have pN := abc_prime_of_power w hp hN part.2.1 pc
  exact (count_euclid w hp pt.1 pt.1 tt pN).elim (fun pt => pt) (fun pt => pt)

#print axioms abc_odd_unique
#print axioms AbcChainLaws
#print axioms abc_chain_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
