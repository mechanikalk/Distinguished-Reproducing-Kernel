import RHProductAdjoint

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

variable {K L : X → X → X → Prop} {g h : X}

variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S H J : (X × X) → (X × X) → Prop}

theorem product_commute_swap : ProjectorsCommute Q e o sign B A ↔ ProjectorsCommute Q e o sign A B :=
  ⟨fun h U V W uv uw => ⟨am_rev (h U W V uw uv).1,am_rev (h U W V uw uv).2⟩,
    fun h U V W uv uw => ⟨am_rev (h U W V uw uv).1,am_rev (h U W V uw uv).2⟩⟩

/-- P_A, P_B and the scalar readings are always self-adjoint. The
    product P_A P_B and its normalization R pass a further test. -/
def ProductAdjointReading (Q : X → X → Prop) (e o : X) (A B : X × X) (q t : X) :=
  let PA := Projector Q e o true A
  let PB := Projector Q e o true B
  let T := Chain PB PA
  let R := Oblique Q e o true A B
  (am_star Q e o q q ∧ am_star Q e o t t) ∧ ¬ SameRow Q t o ∧
  hs_defined Q e PA ∧ hs_defined Q e PB ∧ hs_defined Q e T ∧ hs_defined Q e R ∧
  FormAdjoint Q e o true PA PA ∧ FormAdjoint Q e o true PB PB ∧
  FormAdjoint Q e o true T (Chain PA PB) ∧
  (∀ U V W, R U V → T U W → hs_smul Q e o t V W) ∧
  (FormAdjoint Q e o true T T ↔ ProjectorsCommute Q e o true A B) ∧
  (FormAdjoint Q e o true R R ↔ FormAdjoint Q e o true T T) ∧
  (FormAdjoint Q e o true T T ↔ q = o)

theorem product_adjoint_read (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true A.1 A.2 B.1 B.2 q t)
    (live : ¬ hs_form Q e o true A B o) : ProductAdjointReading Q e o A B q t := by
  obtain ⟨⟨c,_,a,b,ab,_,aa,bb,_,_,_,prod,nn,_⟩,_⟩ :=
    (gram_read (A₁:=A) (A₂:=B) w).mp read
  have na : ¬ SameRow Q a o := fun z => nn ((am_zero w prod).mpr (.inl z))
  have nb : ¬ SameRow Q b o := fun z => nn ((am_zero w prod).mpr (.inr z))
  have nc : ¬ SameRow Q c o := fun z => live ((hs_zero w ab).mp z)
  have test := (product_self_iff w bb nb aa na).trans product_commute_swap
  obtain ⟨comm,alt⟩ := compact_commute (A:=A) (B:=B) w pin read
  have zero : ProjectorsCommute Q e o true A B ↔ q = o :=
    (comm.trans alt).trans ⟨fun h => h.resolve_left live,fun h => .inr h⟩
  have radj := (oblique_self w ab nc).trans (exact_column_iff w pin read).symm
  exact ⟨product_read_real w read,fun z => live ((hs_incident w read).mp z),
    projector_axes w aa na,projector_axes w bb nb,projector_pair_defined w bb nb aa na,
    fun U => oblique_total w (U:=U) ab nc,projector_self w,projector_self w,product_adjoint w,
    fun _ _ _ => product_oblique_scale (A:=A) (B:=B) w read,
    test,radj.trans (test.trans zero).symm,test.trans zero⟩

def ProductAdjointLaws (Q : X → X → Prop) (e o : X) :=
  (∀ sign A B a b, hs_form Q e o sign A A a → ¬ SameRow Q a o →
    hs_form Q e o sign B B b → ¬ SameRow Q b o →
    let PA := Projector Q e o sign A
    let PB := Projector Q e o sign B
    FormAdjoint Q e o sign (Chain PA PB) (Chain PB PA) ∧
    (FormAdjoint Q e o sign (Chain PA PB) (Chain PA PB) ↔ ProjectorsCommute Q e o sign A B)) ∧
  (∀ A B : X × X, ∀ q t, hs_read Q e o true A.1 A.2 B.1 B.2 q t →
    ¬ hs_form Q e o true A B o → ProductAdjointReading Q e o A B q t) ∧
  (∀ x y, ¬ hs_form Q e o true (e,x) (e,y) o →
    ∃ q t, hs_read Q e o true e x e y q t ∧ ProductAdjointReading Q e o (e,x) (e,y) q t)

theorem product_adjoint_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ProductAdjointLaws Q e o := by
  refine ⟨fun _ _ _ _ _ aa na bb nb => ⟨product_adjoint w,product_self_iff w aa na bb nb⟩,
    fun A B _ _ => product_adjoint_read (A:=A) (B:=B) w pin,?_⟩
  intro x y live
  obtain ⟨q,t,read⟩ := hs_affine_compact w x y
  exact ⟨q,t,read,product_adjoint_read (A:=(e,x)) (B:=(e,y)) w pin read live⟩

#print axioms product_commute_swap
#print axioms ProductAdjointReading
#print axioms product_adjoint_read
#print axioms ProductAdjointLaws
#print axioms product_adjoint_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
