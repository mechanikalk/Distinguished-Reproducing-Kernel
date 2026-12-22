import RepeatedPrime
import Paths

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At zero shift a unit flux stays on the unit row. Read the new
    amplitude by taking one step from the norm times the old amplitude. -/
theorem op_step_zero (w : rw_marked Q e o f M D P)
    (step : NormStep Q e o o n u h y j) (he : SameRow Q h e) :
    SameRow Q j e ∧ ∃ v, am_mul Q e o n u v ∧ IntrinsicSum Q v e y := by
  obtain ⟨a,v,ou,ha,nu,vj⟩ := step
  have ao := (am_zero w ou).mpr (.inl am_refl)
  have je := (an_group w).single ((ag_rows w he ao am_refl).mp ha)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  exact ⟨je,v,nu,(ag_rows w am_refl je am_refl).mp vj⟩

/-- The scaled output of the repeated prefix agrees with the
    independently scanned sum at the square. -/
theorem op_prefix_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p r)
    (power : DivisorRead Q e o r c s)
    (one : NormStep Q e o o p e e u h) (two : NormStep Q e o o p u h y j) :
    SameRow Q j e ∧ SameRow Q y s := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) ee pp
  obtain ⟨a,b,pe,pa,be⟩ := op_square_terms w ee hp pow power am_refl
  obtain ⟨he,_⟩ := op_step_zero w one am_refl
  obtain ⟨je,_,pv,ve⟩ := op_step_zero w two he
  have ua := continuant_first w one ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2 pe
  have vb := am_congr w pv pa am_refl ua
  exact ⟨je,(an_group w).single ((ag_rows w vb am_refl am_refl).mp ve) be⟩

/-- The first order supplies q times the prefix sum plus one.
    Add just the prefix sum less its unit to recover the entire scan. -/
theorem op_append_scan (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (free : ¬ CountDvd Q e o q r) (rq : am_mul Q e o r q v)
    (power : DivisorRead Q e o r c s) (read : DivisorRead Q e o v j t)
    (ke : IntrinsicSum Q k e s) (qs : am_mul Q e o q s a) (ae : IntrinsicSum Q a e b) :
    IntrinsicSum Q b k t := by
  have qr := aq_comm w rq (cd_axis w hq.1)
  obtain ⟨_,mul,sum⟩ := op_recurrence w hq (rpow_one w (cd_axis w hq.1)) free qr qr power power read
  have at' := (ag_rows w (am_congr w mul qs am_refl am_refl) am_refl am_refl).mp sum
  exact an_swap w (az_rotate w ke (an_swap w ae) (an_swap w at'))

theorem op_distinct_free (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q) :
    ¬ CountDvd Q e o q p := by
  rintro ⟨k,hk,qk⟩
  have ke := (hp.2.2.2 q k hq.1 hk qk).resolve_left hq.2.2.1
  exact ne (am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A diamond recovers the full scan. The shared trace occurs twice
    in the two outputs and once in the scan. -/
theorem op_diamond_scan (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (gh : am_mul Q e o g h b) (bv : NormAt Q e o b v) (read : DivisorRead Q e o v c s) :
    ∃ t, PairTrace Q e o p q o t ∧ IntrinsicSum Q v e t ∧
      (∃ x j, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j) ∧
      (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k) ∧
      ∀ x j y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k →
        (¬ SameRow Q x y) ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨t,_,tr,_,left,right,all⟩ := op_row_diamond w hi (am_null w) hg hh gp hq' gh
  have ve := diamond_zero w gp hq' gh bv tr
  refine ⟨t,tr,ve,left,right,?_⟩
  intro x j y k path other
  obtain ⟨same,A,B,bx,by',tq,tp⟩ := all x j y k path other
  have pq := norm_mul w gp hq' gh bv
  obtain ⟨_,l,base,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp base).2
  obtain ⟨a,ql,_⟩ := am_total w (cd_axis w hq.1) l
  have vq := ag_distrib w pe (aq_comm w pq (cd_axis w hq.1)) (am_one_right w (cd_axis w hq.1)) ql
  have ae := raq_medial w ve ((an_group w).reversible.toProbeSum.zero (ra_origin w) q).2
    vq ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 tq
  have ap := op_append_scan w hq (op_distinct_free w hp hq ne) pq base read pe ql ae
  obtain ⟨C,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨fun xy => ne (same.mp xy),A,B,C,bx,by',ab,az_rotate w tp (an_swap w ap) (an_swap w ab)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Scale at each of the actual intermediate marks on the repeated
    path. The final step sees the whole sum at the square. -/
theorem op_outer_path (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq : NormAt Q e o h q)
    (pp : am_mul Q e o p p r) (base : DivisorRead Q e o r c s)
    (path : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o g g h b x j) :
    ∃ A a, am_mul Q e o b x A ∧ am_mul Q e o q s a ∧ IntrinsicSum Q a e A := by
  obtain ⟨_,_,_,_,_,gg,ah,fst,snd,third⟩ := path
  have rg := gaussian_axis w hg.1
  obtain ⟨_,_,gu,gl,one⟩ := op_step_scale w hi hg gp (am_one_right w rg) am_one_left am_one_left fst
  obtain ⟨_,_,av,ak,two⟩ := op_step_scale w hi hg gp gg gu gl snd
  obtain ⟨A,_,bx,_,last⟩ := op_step_scale w hi hh hq (aq_comm w ah (gaussian_axis w hh.1)) av ak third
  obtain ⟨ke,vs⟩ := op_prefix_square w hp pp base one two
  obtain ⟨_,a,qv,ae⟩ := op_step_zero w last ke
  exact ⟨A,a,bx,am_move w qv am_refl vs am_refl,ae⟩

/-- Read both outer orders against a common trace. At zero shift
    their sum exceeds the full divisor reading by exactly that trace. -/
theorem op_outer_sum (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) (read : DivisorRead Q e o v c s)
    (left : CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o g g h b p p q t)
    (right : CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o h g g b q p p t)
    (path : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j)
    (other : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k) :
    IntrinsicSum Q v e t ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  have nr := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨_,u,base,_⟩ := divisor_read_exists w (count_mul w hp.1 hp.1 pp) nr
  obtain ⟨A,a,bx,qu,ae⟩ := op_outer_path w hi hp hg hh gp hq' pp base path
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) ee pp
  obtain ⟨z,l,pe,pz,le⟩ := op_square_terms w ee hp pow base am_refl
  have free := op_distinct_free w hp hq ne
  have miss : ¬ CountDvd Q e o q r := fun hit => (count_euclid w hq hp.1 hp.1 pp hit).elim free free
  have al := op_append_scan w hq miss rq base read le qu ae
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have fixed : ∀ {a c}, IntrinsicSum Q p o a → IntrinsicSum Q a e c → SameRow Q c z :=
    fun {_ _} po add => (an_group w).single
      ((ag_rows w ((an_group w).single po (zero p).2) am_refl am_refl).mp add) pe
  obtain ⟨_,_,_,m,bx',_,po,ce,qc,tm⟩ := left.2.2 x j path
  have qm := am_move w qc am_refl (fixed po ce) am_refl
  have ma := (ag_rows w am_refl am_refl (am_congr w bx' bx am_refl am_refl)).mp tm
  have rl := ag_distrib w pe pp (am_one_right w (cd_axis w hp.1)) pz
  have vm := ag_distrib w (az_rotate w rl pe le) (aq_comm w rq (cd_axis w hq.1)) qm qu
  have ve := an_swap w (az_difference w ae (an_swap w ma) (an_swap w vm))
  obtain ⟨B,_,_,_,by',_,po',ce',pc,tl⟩ := right.2.2 y k other
  have bl := (ag_rows w am_refl (am_congr w pc pz am_refl (fixed po' ce')) am_refl).mp tl
  obtain ⟨C,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨ve,A,B,C,bx,by',ab,az_rotate w bl (an_swap w al) (an_swap w ab)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Read the whole divisor sum for a repeated prime and a different
    prime. The two outer orders and the middle order all exist at the
    supplied endpoint. Any realizations of the outer orders suffice. -/
theorem op_cube_scan (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (gg : am_mul Q e o g g a) (ah : am_mul Q e o a h b)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) (read : DivisorRead Q e o v c s) :
    ∃ t, IntrinsicSum Q v e t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b p p q t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g h g b p q p t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b q p p t ∧
      ∀ x j y k,
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j →
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k →
        ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨t,_,left,mid,_,_,right,_⟩ := op_row_cube w hi (am_null w) hg hg hh gp gp hq' gg ah
  obtain ⟨_,_,path⟩ := left.2.1
  obtain ⟨_,_,other⟩ := right.2.1
  have ve := (op_outer_sum w hi hp hq ne hg hh gp hq' pp rq read left right path other).1
  exact ⟨t,ve,left,mid,right,fun _ _ _ _ first last =>
    (op_outer_sum w hi hp hq ne hg hh gp hq' pp rq read left right first last).2⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Supply the two factors, all the marks, the two independent scans
    and the four actual paths from a bound alone at any given turn. -/
theorem op_scans_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hm : rc_count Q e o m) :
    ∃ x a b z p q g h j k u n r v, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
      am_mul Q e o g h k ∧ am_mul Q e o g g j ∧ am_mul Q e o j h u ∧
      am_mul Q e o p q n ∧ am_mul Q e o p p r ∧ am_mul Q e o r q v ∧
      NormAt Q e o k n ∧ NormAt Q e o u v ∧ Divides Q e o i u z ∧
      (∃ c s t X₁ J₁ Y₁ K₁ A B C, DivisorRead Q e o n c s ∧
        PairTrace Q e o p q o t ∧ IntrinsicSum Q n e t ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g k X₁ J₁ ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h k Y₁ K₁ ∧
        am_mul Q e o k X₁ A ∧ am_mul Q e o k Y₁ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
      ∃ c s t X₂ J₂ Y₂ K₂ A B C, DivisorRead Q e o v c s ∧
        TripleTrace Q e o p p q o t ∧ IntrinsicSum Q v e t ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h u X₂ J₂ ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g u Y₂ K₂ ∧
        am_mul Q e o u X₂ A ∧ am_mul Q e o u Y₂ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨x,a,b,z,p,q,r,v,g,h,j,k,u,hx,mx,_,xx,ae,xi,hp,hq,ne,mp,mq,pp,rq,_,
    hg,hh,gp,hq',gg,gh,_,jh,_,uv,uz,_⟩ := op_prime_cube_far w hi ee hm
  obtain ⟨n,kn,_⟩ := gaussian_norm w hi (gaussian_mul w hi hg.1 hh.1 gh)
  have pq := norm_mul w gp hq' gh kn
  refine ⟨x,a,b,z,p,q,g,h,j,k,u,n,r,v,hx,mx,xx,ae,xi,hp,hq,ne,mp,mq,
    hg,hh,gp,hq',gh,gg,jh,pq,pp,rq,kn,uv,uz,?_,?_⟩
  · obtain ⟨c,s,read,_⟩ := divisor_read_exists w (count_mul w hp.1 hq.1 pq) (aq_live w pq hp.2.1 hq.2.1)
    obtain ⟨t,tr,nt,⟨X₁,J₁,left⟩,⟨Y₁,K₁,right⟩,all⟩ :=
      op_diamond_scan w hi hp hq ne hg hh gp hq' gh kn read
    obtain ⟨_,A,B,C,ax,by',ab,ts⟩ := all X₁ J₁ Y₁ K₁ left right
    exact ⟨c,s,t,X₁,J₁,Y₁,K₁,A,B,C,read,tr,nt,left,right,ax,by',ab,ts⟩
  obtain ⟨c,s,read,_⟩ := divisor_read_exists w (count_mul w (count_mul w hp.1 hp.1 pp) hq.1 rq)
    (aq_live w rq (aq_live w pp hp.2.1 hp.2.1) hq.2.1)
  obtain ⟨t,vt,first,_,last,all⟩ := op_cube_scan w hi hp hq ne hg hh gp hq' gg jh pp rq read
  obtain ⟨X₂,J₂,left⟩ := first.2.1
  obtain ⟨Y₂,K₂,right⟩ := last.2.1
  obtain ⟨A,B,C,ax,by',ab,ts⟩ := all X₂ J₂ Y₂ K₂ left right
  exact ⟨c,s,t,X₂,J₂,Y₂,K₂,A,B,C,read,first.1,vt,left,right,ax,by',ab,ts⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- No prime labels are required on a two-step path. Recover the first
    one at the unit and the second one at the intermediate mark. -/
theorem op_via_factors (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b y j) :
    PrimeEquation Q e o i p ∧ ∃ q, PrimeEquation Q e o i q ∧ am_mul Q e o q p b := by
  obtain ⟨_,_,⟨_,_,_,_,_,fst,_⟩,⟨_,_,_,_,_,snd,_⟩⟩ := path
  obtain ⟨a,ha,ae⟩ := (residual_prime_iff w hi (fun _ => Iff.rfl) fst.1 (am_one_live w)).mp fst.2.1
  have ea := aq_comm w ae am_unit
  have ap : Associate Q e o i a p := ⟨e,unit_one w hi,ea⟩
  have hp := (prime_iff_atom w hi).mpr (atom_associate w hi ((prime_iff_atom w hi).mp ha) ap)
  exact ⟨hp,(residual_prime_iff w hi (fun _ => Iff.rfl) snd.1 hp.2.1).mp snd.2.1⟩

/-- Even one two-step path ending at a divisor precludes primality.
    The last cofactor may be a unit and the two steps may coincide. -/
theorem op_via_obstruction (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t p b y j)
    (bz : Divides Q e o i b z) : ¬ PrimeEquation Q e o i z := by
  intro prime
  obtain ⟨hp,q,hq,qp⟩ := op_via_factors w hi path
  obtain ⟨u,hu,bu⟩ := bz
  obtain ⟨v,pu,_⟩ := am_total w (gaussian_axis w hp.1) u
  have qv := op_reassociate w qp pu bu
  have atom := (prime_iff_atom w hi).mp prime
  obtain ⟨_,a,ha,va⟩ := (atom.2.2.2 q v hq.1 (gaussian_mul w hi hp.1 hu pu) qv).resolve_left
    ((prime_iff_atom w hi).mp hq).2.2.1
  obtain ⟨l,ua,_⟩ := am_total w (gaussian_axis w hu) a
  exact ((prime_iff_atom w hi).mp hp).2.2.1
    ⟨hp.1,l,gaussian_mul w hi hu ha ua,op_reassociate w pu ua va⟩

end

#print axioms op_step_zero
#print axioms op_prefix_square
#print axioms op_append_scan
#print axioms op_distinct_free
#print axioms op_diamond_scan
#print axioms op_outer_path
#print axioms op_outer_sum
#print axioms op_cube_scan
#print axioms op_scans_far
#print axioms op_via_factors
#print axioms op_via_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
