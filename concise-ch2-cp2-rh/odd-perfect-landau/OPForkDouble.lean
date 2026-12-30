import OPFifthLimit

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

/-- Each row of S has two distinct rows of T. The relation
    respects the choice of parent name, covers T, and never
    assigns the same target row to different parent rows. -/
def OPForkDouble (Q : X → X → Prop) (S T : X → Prop) (R : X → X → Prop) : Prop :=
  (∀ x y a, S x → S y → SameRow Q x y → R x a → R y a) ∧
  (∀ y, T y → ∃ x, S x ∧ R x y) ∧
  (∀ x y a b, S x → S y → T a → T b → R x a → R y b → SameRow Q a b → SameRow Q x y) ∧
  ∀ x, S x → ∃ a b, T a ∧ T b ∧ R x a ∧ R x b ∧ (¬ SameRow Q a b) ∧
    ∀ c, T c → R x c → SameRow Q c a ∨ SameRow Q c b

/-- Remove one parent row together with its two target rows.
    The same relation on the remaining rows still has two
    targets per parent. Restore both targets to the product. -/
theorem op_fork_double {S T : X → Prop} {R : X → X → Prop}
    (w : rw_marked Q e o f M D P) (prod : OPRowProduct Q e o S h v)
    (ct : ∀ a, T a → rc_count Q e o a) (lift : OPForkDouble Q S T R)
    (hh : IntrinsicSum Q h h i) : ∃ u, OPRowProduct Q e o T i u := by
  refine op_row_induct prod (fun U j _ => ∀ (W : X → Prop) l,
    (∀ a, W a → rc_count Q e o a) → OPForkDouble Q U W R → IntrinsicSum Q j j l →
      ∃ u, OPRowProduct Q e o W l u) ?_ ?_ T i ct lift hh
  · intro U j _ empty jo _ W l _ pair jj
    have lo := am_trans (am_rev ((rc_add_zero w jo).mp jj)) jo
    refine ⟨e,fun _ start _ => start W l e ?_ lo am_refl⟩
    intro a wa
    obtain ⟨x,ux,_⟩ := pair.2.1 a wa
    exact empty x ux
  intro U V x j k _ _ ux _ drop _ ih jk _ W l counts pair kk
  obtain ⟨move,onto,unique,both⟩ := pair
  obtain ⟨a,b,wa,wb,xa,xb,ab,only⟩ := both x ux
  let A := fun c => W c ∧ ¬ SameRow Q c a
  let B := fun c => A c ∧ ¬ SameRow Q c b
  have sub : ∀ y, V y → U y := fun y vy => ((drop y).mp vy).1
  have keep : ∀ y c, V y → W c → R y c → B c := by
    intro y c vy wc yc
    have ne := ((drop y).mp vy).2
    exact ⟨⟨wc,fun ca => ne (unique y x c a (sub y vy) ux wc wa yc xa ca)⟩,
      fun cb => ne (unique y x c b (sub y vy) ux wc wb yc xb cb)⟩
  have cut : OPForkDouble Q V B R := by
    refine ⟨fun y z c vy vz => move y z c (sub y vy) (sub z vz),?_,
      fun y z c d vy vz bc bd => unique y z c d (sub y vy) (sub z vz) bc.1.1 bd.1.1,?_⟩
    · intro c bc
      obtain ⟨y,uy,yc⟩ := onto c bc.1.1
      refine ⟨y,(drop y).mpr ⟨uy,?_⟩,yc⟩
      intro eq
      exact (only c bc.1.1 (move y x c uy ux eq yc)).elim bc.1.2 bc.2
    intro y vy
    obtain ⟨c,d,wc,wd,yc,yd,cd,all⟩ := both y (sub y vy)
    exact ⟨c,d,keep y c vy wc yc,keep y d vy wd yd,yc,yd,cd,fun r br => all r br.1.1⟩
  obtain ⟨n,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  obtain ⟨m,jk'⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨u,rows⟩ := ih B n (fun c bc => counts c bc.1.1) cut jj
  obtain ⟨z,hz,bu⟩ := cd_mul w (counts b wb) (op_row_counts w rows).2
  obtain ⟨r,_,az⟩ := cd_mul w (counts a wa) hz
  have tail := op_row_push (S := A) (T := B) (counts b wb) ⟨wb,fun ba => ab (am_rev ba)⟩
    (fun _ => Iff.rfl) rows ((rc_add_step w jk jj).mp jk') bu
  exact ⟨r,op_row_push (S := W) (T := A) (counts a wa) wa (fun _ => Iff.rfl)
    tail ((rc_add_step w jk (an_swap w jk')).mp kk) az⟩

#print axioms OPForkDouble
#print axioms op_fork_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
