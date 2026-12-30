import BCvRows
import BCvValue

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

/-- Partition an ordinary scan by the residue at the preceding index. -/
def BCvStep (Q : X → X → Prop) (e o p : X) (R : X → X → Prop) (i t : X) : Prop :=
  rc_count Q e o t ∧ Smaller Q e o t p ∧ ∃ x, IntrinsicSum Q x e i ∧ R x t

/-- Partition a grid by the label of its first coordinate. -/
def BCvOn (Q : X → X → Prop) (e o p : X) (R : X → X → Prop) (i t : X) : Prop :=
  rc_count Q e o t ∧ Smaller Q e o t p ∧
    ∃ x y, BQCell Q e o p i x y ∧ R x t

theorem bcv_less (w : rw_marked Q e o f M D P)
    (xp : Smaller Q e o x p) (xi : IntrinsicSum Q x e i) : Within Q e o i p := by
  obtain ⟨z,hz,nz,xz⟩ := xp
  obtain ⟨a,ha,az⟩ := (rc_cases hz).resolve_left nz
  exact ⟨a,ha,defect_assoc w xi (an_swap w az) xz⟩

theorem bcv_limits (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (im : Within Q e o i m)
    (cell : BQCell Q e o p i x y) :
    rc_count Q e o x ∧ rc_count Q e o y ∧ Smaller Q e o x p ∧ Smaller Q e o y p := by
  obtain ⟨a,b,ha,hb,⟨r,hr,nr,ar⟩,⟨s,hs,ns,bs⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 sq).1 i hi ni im
  obtain ⟨ax,by'⟩ := single i x y am_refl cell
  exact ⟨count_move w ha ax,count_move w hb by',
    ⟨r,hr,nr,(ag_rows w ax am_refl am_refl).mp ar⟩,
    ⟨s,hs,ns,(ag_rows w by' am_refl am_refl).mp bs⟩⟩

theorem bcv_steps (w : rw_marked Q e o f M D P) (src : BCvRange Q e o p R) :
    BCvLabel Q e o p p C (BCvStep Q e o p R) := by
  rintro i ⟨hi,ni,_,_⟩
  obtain ⟨x,hx,xi⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨t,ht,tp,xt⟩ := src.1 x hx
  refine ⟨⟨t,ht,tp,ht,tp,x,xi,xt⟩,?_,?_⟩
  · rintro u v ⟨hu,up,a,ai,au⟩ ⟨hv,vp,b,bi,bv⟩
    exact src.2.1 a u v hu hv up vp au (src.2.2 b a v v bv (rc_injective w bi ai am_refl) am_refl)
  rintro u v ⟨hu,⟨z,hz,nz,uz⟩,a,ai,au⟩ uv
  exact ⟨count_move w hu uv,⟨z,hz,nz,(ag_rows w uv am_refl am_refl).mp uz⟩,
    a,ai,src.2.2 a a u v au am_refl uv⟩

theorem bcv_labels (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (src : BCvRange Q e o p R) :
    BCvLabel Q e o p m C (BCvOn Q e o p R) := by
  rintro i ⟨hi,ni,im,_⟩
  obtain ⟨x,y,hx,_,_,_,cell,_⟩ := (bq_grid w hp.1 hp.2.1 sq).1 i hi ni im
  obtain ⟨t,ht,tp,xt⟩ := src.1 x hx
  refine ⟨⟨t,ht,tp,ht,tp,x,y,cell,xt⟩,?_,?_⟩
  · rintro u v ⟨hu,up,a,b,ab,au⟩ ⟨hv,vp,c,d,cd,cv⟩
    exact src.2.1 a u v hu hv up vp au
      (src.2.2 c a v v cv (bq_cell_unique w hp.1 cd ab am_refl).1 am_refl)
  rintro u v ⟨hu,⟨z,hz,nz,uz⟩,a,b,ab,au⟩ uv
  exact ⟨count_move w hu uv,⟨z,hz,nz,(ag_rows w uv am_refl am_refl).mp uz⟩,
    a,b,ab,src.2.2 a a u v au am_refl uv⟩

theorem bcv_row (w : rw_marked Q e o f M D P) (src : BCvRange Q e o p R)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i p →
      (C i ↔ SameRow Q e e ∧ BCvStep Q e o p R i t)) :
    BCvRow Q e o p C (fun x => R x t) := by
  intro i x hx xp xi
  have eq := test i (rc_succ hx xi) (roc_live w hx xi) (bcv_less w xp xi)
  refine ⟨fun yes => ?_,fun xt => eq.mpr ⟨am_refl,ht,tp,x,xi,xt⟩⟩
  obtain ⟨_,_,_,y,yi,yt⟩ := eq.mp yes
  exact src.2.2 y x t t yt (rc_injective w yi xi am_refl) am_refl

/-- A single value class in the original grid is a rectangle. -/
theorem bcv_affine (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      (C i ↔ BUHit Q e o A B p i ∧ BCvOn Q e o p (BCvValue Q e o A B p) i t)) :
    BCvTable Q e o p m C (fun x y => BCvValue Q e o A B p x t ∧ BCvRoot Q e o p y t) := by
  intro i x y hi ni im cell
  obtain ⟨hx,hy,_,_⟩ := bcv_limits w hp sq hi ni im cell
  have eq := test i hi ni im
  have hit := bu_cell w hA hB hp cell
  constructor
  · intro yes
    obtain ⟨pt,_,_,u,v,other,ut⟩ := eq.mp yes
    have xt := bcv_value_move w ut (bq_cell_unique w hp.1 other cell am_refl).1 am_refl
    exact ⟨xt,(bcv_probe w hp hA hB hx hy xt).mp (hit.mp pt)⟩
  rintro ⟨xt,yt⟩
  exact eq.mpr ⟨hit.mpr ((bcv_probe w hp hA hB hx hy xt).mpr yt),ht,tp,x,y,cell,xt⟩

#print axioms BCvStep
#print axioms BCvOn
#print axioms bcv_less
#print axioms bcv_limits
#print axioms bcv_steps
#print axioms bcv_labels
#print axioms bcv_row
#print axioms bcv_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
