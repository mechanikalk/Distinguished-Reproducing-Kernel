import OPTowerTag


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


/-- After the rows are fixed, an arbitrary positive B with at
    most m prime divisors cannot contain every length. The first
    J rows absorb the bases that may be in the multiplier u. -/
theorem op_tower_avoid {A B Y E C J H U V R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (dl : am_mul Q e o d l E) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h p)
    (pe : IntrinsicSum Q p e Y) (zz : IntrinsicSum Q z z Y)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hz : rc_count Q e o z)
    (uz : am_mul Q e o u z R) (cr : CountDvd Q e o C R)
    (oc : ¬ CountDvd Q e o d C) (rows : OPFocusRows Q e o d r C H)
    (uj : Smaller Q e o u J) (hJ : rc_count Q e o J)
    (me : am_mul Q e o m E U) (sum : IntrinsicSum Q J U V) (high : Smaller Q e o V H)
    (hb : rc_count Q e o B) (nb : ¬ SameRow Q B o) (few : OPFew Q e o B m) :
    ∃ L q j a i b s x, rc_count Q e o L ∧ IntrinsicSum Q L e r ∧ CountPrime Q e o q ∧
      Within Q e o J q ∧ CountDvd Q e o q C ∧ CountDvd Q e o q z ∧
      CountMultiplicity Q e o q C j ∧ rpow_at Q e o q j a ∧ DivisorRead Q e o a i b ∧
      rpow_at Q e o r x b ∧ IntrinsicSum Q j e s ∧ CountPrime Q e o s ∧
      (¬ CountDvd Q e o d s) ∧ CountDvd Q e o s L ∧ (¬ CountDvd Q e o s B) := by
  have one := count_one w
  have hd := rc_succ one two
  have hE := count_mul w hd (rc_succ (rc_succ hd three) four) dl
  have nE := aq_live w dl (roc_live w one two) (roc_live w (rc_succ hd three) four)
  have hU := count_mul w few.1 hE me
  have hV := count_add w hJ hU sum
  obtain ⟨_,_,read,_,_,_⟩ := divisor_read_exists w hb nb
  obtain ⟨f',v,prod⟩ := op_tail_rows w read
  have fm := few.2 _ _ _ prod (fun _ hit => hit)
  obtain ⟨F,place,sep⟩ := op_tower_ordinal w prod
  obtain ⟨L,S,P',hl,le,src,all⟩ := rows
  have oq : ∀ q, S q → ¬ CountDvd Q e o d q :=
    fun q sq dq => oc (cd_trans w dq (all q sq).2.1)
  refine (op_orbit_inject w _ hV src (fun q sq => (all q sq).1)
    (OPTowerTag Q e o r B J E F) ?_
    (fun q p _ _ sq sp left right eq => op_tower_tag w two hr odd hE (all q sq).1 (oq q sq)
      (all p sp).1 (oq p sp) sep left right eq)).resolve_right (read_no_back w high)
  intro q sq
  obtain ⟨hq,qc,j,a,i,b,s,x,tj,full,power,rx,je,hs,os,sl⟩ := all q sq
  rcases op_bound w hJ hq.1 with jq|qj
  · have qz := (count_euclid w hq hu hz uz (cd_trans w qc cr)).resolve_left
      (fun qu => read_no_back w uj (within_trans w jq (divisor_within w hq.1 nu qu)))
    rcases cd_decide w hs.1 hb with sb|miss
    · obtain ⟨y,hy,yf,sy⟩ := place s ⟨hs,sb⟩
      have ym := (op_bound w few.1 hy).resolve_left fun my => read_no_back w yf (within_trans w fm my)
      have nj := (multiplicity_support w hq tj).mp qc
      have hj := rpow_count full
      have dj := op_twice w one nj ⟨j,hj,am_one_left⟩
        (fun eq => os (cd_move w (cd_self w hd) am_refl
          (am_rev ((an_group w).single ((ag_rows w eq am_refl am_refl).mp je) two)))) two
      obtain ⟨Z,pow8,xz⟩ :=
        op_tower_height w two three four dl hr hg eg dg pow first pe zz hq qz full nj dj power rx
      have rb := op_donor_power_hit w hr rx hq full power nj
        (cd_self w (count_read_counts w power.2).2.2)
      have nx := (multiplicity_support w hr ((multiplicity_power w hr rx r).1 am_refl)).mp rb
      obtain ⟨c,hc,ce,key⟩ := op_tower_bucket w hj (rpow_count rx) nx pow8 nE xz
      obtain ⟨a',b',M,ye,ac,jb,hM,mv,jm⟩ :=
        op_orbit_label w hJ few.1 hE me sum hy ym hc ce
      exact .inr ⟨M,hM,mv,.inr ⟨jm,s,y,c,a',b',hs,sb,sy,hy,hc,ce,ye,ac,jb,j,a,i,b,x,
        full,nj,je,power,rx,key⟩⟩
    exact .inl ⟨L,q,j,a,i,b,s,x,hl,le,hq,jq,qc,qz,tj,full,power,rx,je,hs,os,sl,miss⟩
  have qv := (op_bound w hV hq.1).resolve_left
    (fun vq => read_no_back w qj (within_trans w ⟨U,hU,sum⟩ vq))
  exact .inr ⟨q,hq.1,qv,.inl ⟨qj,am_refl⟩⟩

#print axioms op_tower_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
