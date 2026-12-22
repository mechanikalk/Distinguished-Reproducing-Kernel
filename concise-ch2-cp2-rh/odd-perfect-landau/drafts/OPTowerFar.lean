import OPTowerAvoid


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


/-- Every list represented by the prime divisors of a positive
    count B misses a realized length when its size is at most h. -/
def OPTowerEscape (Q : X → X → Prop) (e o d r C Z J h : X) : Prop :=
  ∀ B, rc_count Q e o B → (¬ SameRow Q B o) → OPFew Q e o B h →
    ∃ l q j a i b s x, rc_count Q e o l ∧ IntrinsicSum Q l e r ∧ CountPrime Q e o q ∧
      Within Q e o J q ∧ CountDvd Q e o q C ∧ CountDvd Q e o q Z ∧
      CountMultiplicity Q e o q C j ∧ rpow_at Q e o q j a ∧ DivisorRead Q e o a i b ∧
      rpow_at Q e o r x b ∧ IntrinsicSum Q j e s ∧ CountPrime Q e o s ∧
      (¬ CountDvd Q e o d s) ∧ CountDvd Q e o s l ∧ (¬ CountDvd Q e o s B)

/-- In particular the predecessor itself has more than h prime rows. -/
theorem op_tower_many {C Z J : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (escape : OPTowerEscape Q e o d r C Z J h)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r) : ¬ OPFew Q e o l h := by
  intro few
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨k,_,_,_,_,_,_,_,_,ke,_,_,_,_,_,_,_,_,_,_,_,sk,miss⟩ := escape l hl nl few
  exact miss (cd_move w sk am_refl (rc_injective w ke le am_refl))

/-- Choose one threshold before n and p. The count B to be
    avoided can be chosen after the entire factorization. -/
theorem op_tower_far {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ N W J H E I V, rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
      am_mul Q e o d l E ∧ am_mul Q e o h E I ∧ IntrinsicSum Q J I V ∧ Smaller Q e o V H ∧
      ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q r k A f' b R j i L u g C c' U z Z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
          (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
          CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
          SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
          am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
          rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
          Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
          CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
          OPFocusRows Q e o d r C H ∧ rc_count Q e o Z ∧ am_mul Q e o u Z R ∧
          IntrinsicSum Q Z Z q ∧ OPResidueBound Q e o d r u R ∧
          OPTowerEscape Q e o d r C Z J h := by
  have one := count_one w
  have hd := rc_succ one two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨E,hE,dl⟩ := cd_mul w hd (rc_succ (rc_succ hd three) four)
  obtain ⟨I,hI,he⟩ := cd_mul w hh hE
  obtain ⟨W,hW,kw⟩ := cd_mul w hK hd
  obtain ⟨J,hJ,wj⟩ := cd_mul w hW hd
  obtain ⟨V,ji⟩ := plus J I
  have hV := count_add w hJ hI ji
  obtain ⟨N,W',J',H,hN,kd,wd,high,all⟩ := op_focus_return w two three four hK hV
  have eq := am_congr w wd wj (am_congr w kd kw am_refl am_refl) am_refl
  have nH : ¬ SameRow Q H o := fun ho =>
    read_no_back w high ⟨V,hV,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
  refine ⟨N,W,J,H,E,I,V,hN,kw,wj,dl,he,ji,high,?_⟩
  intro n c s p a y x read odd perfect big hp pn pp pa ky nx
  obtain ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,hm,pm,free,pe,hr,rm,pow,power,bp,vk,ke,hl,
    ar,miss,base,hu,ne,ou,uj',au,rr,qu,cr,scan,ru,rows⟩ :=
    all n c s p a y x read odd perfect big hp pn pp pa ky nx
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have rn : CountDvd Q e o R n := cd_trans w
    ⟨A,(count_read_counts w power.2).1,aq_comm w ar (cd_axis w (count_read_counts w base.2).1)⟩ mn
  have op' := fun dp => odd (cd_trans w dp pn)
  have or' := fun dr => odd (cd_trans w (cd_trans w dr rm) mn)
  have gap := op_residue_exact w two hr or' pow power hp op' bp base
    (fun dd => odd (cd_trans w dd rn)) hu ne ou au pe rr qu
  obtain ⟨Z,G',hZ,uz,zz,hg,eg,dg⟩ := op_orbit_base w two hr hp op' hu pe rr qu rows nH
  obtain ⟨v',hv',nv',uv⟩ := uj'
  have uj : Smaller Q e o u J := ⟨v',hv',nv',(ag_rows w am_refl am_refl eq).mp uv⟩
  have nu : ¬ SameRow Q u o := fun uo => ou (cd_zero w hd uo)
  have be := (ag_rows w (am_rev bp) am_refl am_refl).mp pe
  have ne' := aq_live w dl (roc_live w one two) (roc_live w (rc_succ hd three) four)
  have hv := within_trans w (op_isolate_gap w hE ne' hh (aq_comm w he (cd_axis w hE)))
    ⟨J,hJ,an_swap w ji⟩
  have hk := op_limit_strict w hh (rpow_count pow) hv vk
  refine ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,C,c',U,z,Z,hm,pm,free,pe,hr,rm,pow,power,bp,hk,ke,hl,
    ar,miss,base,hu,ne,ou,uj,au,rr,qu,cr,scan,ru,rows,hZ,uz,zz,gap,?_⟩
  intro B hb nb few
  exact op_tower_avoid w two three four dl hr or' hg eg dg pow power be zz hu nu hZ uz cr
    (fun dc => odd (cd_trans w (cd_trans w dc cr) rn)) rows uj hJ he ji high hb nb few

#print axioms OPTowerEscape
#print axioms op_tower_many
#print axioms op_tower_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
