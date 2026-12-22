import OPOrbitUniform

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


/-- Under the cubic comparison, one long prime length lies strictly
    below the first prime length. All pure readings on the half
    reading have uniformly small exponent relative to k. -/
theorem op_orbit_tail {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    ∃ D' F B N W J H E I, IntrinsicSum Q h h D' ∧ IntrinsicSum Q D' D' F ∧
      rc_count Q e o B ∧ Within Q e o F B ∧ rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
      IntrinsicSum Q B e E ∧ IntrinsicSum Q J E I ∧ Smaller Q e o E H ∧
      ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q r k A f' b R j i L u g C c' U z Z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
          (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
          CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
          SameRow Q b p ∧ Smaller Q e o B k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
          am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
          rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
          Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
          CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
          OPFocusRows Q e o d r C H ∧ rc_count Q e o Z ∧ am_mul Q e o u Z R ∧
          IntrinsicSum Q Z Z q ∧ OPResidueBound Q e o d r u R ∧
          (∀ Q' j' Y i' b' x' y', CountPrime Q e o Q' → rpow_at Q e o Q' j' Y →
            (¬ SameRow Q j' o) → CountDvd Q e o Y Z → DivisorRead Q e o Y i' b' →
            rpow_at Q e o r x' b' → am_mul Q e o h x' y' → Within Q e o y' k) ∧
          ∃ a' Q' j' Y i' b' x' L' y', rc_count Q e o a' ∧ IntrinsicSum Q a' e r ∧
            CountPrime Q e o Q' ∧ Within Q e o I Q' ∧ CountDvd Q e o Q' C ∧
            CountMultiplicity Q e o Q' C j' ∧ rpow_at Q e o Q' j' Y ∧ CountDvd Q e o Y Z ∧
            DivisorRead Q e o Y i' b' ∧ rpow_at Q e o r x' b' ∧
            IntrinsicSum Q j' e L' ∧ CountPrime Q e o L' ∧ (¬ CountDvd Q e o d L') ∧
            CountDvd Q e o L' a' ∧ Smaller Q e o E L' ∧ Smaller Q e o L' L ∧
            am_mul Q e o h x' y' ∧ Within Q e o y' k := by
  obtain ⟨D',F,B,dd,ff,hB,fb,all⟩ := op_orbit_uniform w two hh nh
  obtain ⟨N,W,J,H,E,I,hN,kw,wj,be,je,eh,far⟩ := op_orbit_far w two three four hK hB
  have hE := rc_succ hB be
  have nH : ¬ SameRow Q H o := fun ho =>
    read_no_back w eh ⟨E,hE,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
  refine ⟨D',F,B,N,W,J,H,E,I,dd,ff,hB,fb,hN,kw,wj,be,je,eh,?_⟩
  intro n c s p a y x read odd perfect big hp pn pp pa ky nx
  obtain ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,Z,hm,pm,free,pe,hr,rm,pow,power,bp,bk,ke,hL,
    ar,miss,base,hu,ne,ou,uj,au,rr,qu,cr,scan,ru,rows,hZ,uz,zz,gap,long⟩ :=
    far n c s p a y x read odd perfect big hp pn pp pa ky nx
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have op' := fun dp => odd (cd_trans w dp pn)
  have or' := fun dr => odd (cd_trans w (cd_trans w dr rm) mn)
  obtain ⟨_,G,_,_,_,hg,eg,dg⟩ := op_orbit_base w two hr hp op' hu pe rr qu rows nH
  have plus := (ag_rows w (am_rev bp) am_refl am_refl).mp pe
  have bound := all r G k A f' b q Z
  refine ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,Z,hm,pm,free,pe,hr,rm,pow,power,bp,bk,ke,hL,
    ar,miss,base,hu,ne,ou,uj,au,rr,qu,cr,scan,ru,rows,hZ,uz,zz,gap,
    fun Q' j' Y i' b' x' y' => bound Q' j' Y i' b' x' y' hr hg eg dg bk pow power plus zz,?_⟩
  obtain ⟨a',Q',j',Y,i',b',L',x',ha,le,hq,iq,qc,_,tj,full,readY,rx,jl,hl,ol,la,el⟩ := long
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w (rc_succ (count_one w) two) uo)
  have no : ¬ CountDvd Q e o Q' u := fun div => read_no_back w uj
    (within_trans w ⟨E,hE,je⟩ (within_trans w iq (divisor_within w hq.1 nu div)))
  obtain ⟨V,pv,vc⟩ := (multiplicity_greatest w hq tj).1
  have yc := cd_move w vc (rpow_congr w pv full am_refl am_refl) am_refl
  have yz := op_power_cancel w hq full hu hZ no uz (cd_trans w yc cr)
  have nj := (multiplicity_support w hq tj).mp qc
  have hit := op_donor_power_hit w hr rx hq full readY nj
    (cd_self w (count_read_counts w readY.2).2.2)
  have nx' := (multiplicity_support w hr ((multiplicity_power w hr rx r).1 am_refl)).mp hit
  have length := op_orbit_length w two hr hq hg eg dg pow power plus zz full readY rx nj yz ke
  have drop := op_orbit_drop w two hr or' pow power hp op' bp ke hL ha le
    (rpow_count full) jl hl la (rpow_count rx) nx' length
  obtain ⟨y',_,mx⟩ := cd_mul w hh (rpow_count rx)
  exact ⟨a',Q',j',Y,i',b',x',L',y',ha,le,hq,iq,qc,tj,full,yz,readY,rx,jl,hl,ol,la,el,drop,mx,
    bound Q' j' Y i' b' x' y' hr hg eg dg bk pow power plus zz hq full nj yz readY rx mx⟩

#print axioms op_orbit_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
