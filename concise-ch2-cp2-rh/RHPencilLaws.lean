import RHNormalizedComplement
import RHPencilChart
import RHTransverse
import RHBisectorLaws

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- One pair of nonzero constants for the entire plane and its bracket. -/
def ComplementLaws (Q : X → X → Prop) (e o f : X) : Prop :=
  ∀ sign E p d ν l, hp_coords Q e o f E p → hs_pair Q e o sign E.1 p E.1 p d →
    ¬ SameRow Q d o → AlternatingVolume Q e o ν →
    ν (e,o,o) (o,e,o) (o,o,e) l → ¬ SameRow Q l o →
    ∃ n j m k, am_mul Q e o l d n ∧ am_mul Q e o n j e ∧
      am_star Q e o l m ∧ am_mul Q e o k m j ∧ ¬ SameRow Q j o ∧ ¬ SameRow Q k o ∧
      (∀ A x, hp_coords Q e o f A x → hs_pair Q e o sign E.1 p A.1 x o →
        ∃ U u, ScaledPole Q e o f sign j E p A x U u ∧
          (∀ Y z i, hp_coords Q e o f Y z → (ν E Y U i ↔ hs_pair Q e o sign Y.1 z A.1 x i)) ∧
          (¬ hp_same Q A (o,o,o) → hp_coords Q e o f U u ∧ ¬ hp_same Q U (o,o,o) ∧
            ∀ c z, (hs_pair Q e o sign c z E.1 p o ∧ hs_pair Q e o sign c z A.1 x o) ↔
              ∃ b, hs_smul Q e o b (U.1,u) (c,z))) ∧
      (∀ A x B y U u V v a b r,
        hs_pair Q e o sign E.1 p B.1 y o → ScaledPole Q e o f sign j E p A x U u →
        ScaledPole Q e o f sign j E p B y V v → ν E A B a → am_star Q e o a b →
        am_mul Q e o k b r → ν E U V r)

theorem complement_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ComplementLaws Q e o f := by
  intro sign E p d ν l ep pp nd law unit nl
  obtain ⟨l',rl,atUnit,_⟩ := volume_classification w pin law
  have eq := (atUnit l).mp unit
  subst l'
  obtain ⟨n,ld,_⟩ := am_total w rl d
  obtain ⟨j,rj,live,_,nj,_⟩ := am_inverse w (am_closed w ld (hs_axis w pp)) (aq_live w ld nl nd)
  obtain ⟨m,rm,lm,_⟩ := am_star_total w rl
  obtain ⟨k,km⟩ := ap_divide w rm rj (fun z => nl ((aq_star_zero w lm).mp z))
  refine ⟨n,j,m,k,ld,nj,lm,km,live,fun z => live ((am_zero w km).mpr (.inl z)),?_,?_⟩
  · intro A x ax pa
    obtain ⟨U,u,sc⟩ := scaled_pole_total w sign rj ep ax
    exact ⟨U,u,sc,fun _ _ _ => normalized_eval w pin law unit pp pa ld nj sc,
      fun na => normalized_span w pp nd pa na nj sc⟩
  intro A x B y U u V v a b r pb
  exact normalized_bracket w pin law unit pp pb ld nj lm km

/-- Every defined line ratio yields a uniquely determined pencil result. -/
theorem pencil_graph (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ep : hp_coords Q e o f E p) (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (cz : hp_coords Q e o f C z) (ft : hp_coords Q e o f F t)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) (pb : hs_pair Q e o sign E.1 p B.1 y o)
    (pc : hs_pair Q e o sign E.1 p C.1 z o) (pf : hs_pair Q e o sign E.1 p F.1 t o)
    (read : LineCross Q e o (hp_det Q e o) E A B C F r) :
    Aligned Q e r ∧ ∀ s, PencilCross Q e o f sign E A B C F x y z t s ↔ am_star Q e o r s := by
  have get {s} (rs : am_star Q e o r s) :=
    (pencil_conjugate w pin ep pp nd ax by' cz ft pa pb pc pf rs).mp read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,mul⟩ := read
  have rr := ad_axis w mul
  obtain ⟨i,_,ri,_⟩ := am_star_total w rr
  refine ⟨rr,?_⟩
  intro s
  refine ⟨?_,get⟩
  intro h
  have eq := pencil_unique w pin h (get ri)
  subst s
  exact ri

/-- Apply to the two pencil graphs on the common domain. -/
theorem pencil_compatible (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {left right : X → Prop}
    (one : Aligned Q e r ∧ ∀ z, left z ↔ am_star Q e o r z)
    (two : Aligned Q e s ∧ ∀ z, right z ↔ am_star Q e o s z) :
    r = s ↔ ∃ z, left z ∧ right z := by
  constructor
  · rintro rfl
    obtain ⟨z,_,rz,_⟩ := am_star_total w one.1
    exact ⟨z,(one.2 z).mpr rz,(two.2 z).mpr rz⟩
  rintro ⟨z,h,g⟩
  exact pin (rw_exact pin two.1) (am_star_congr w (am_star_rev w ((one.2 z).mp h))
    (am_star_rev w ((two.2 z).mp g)) am_refl)

def PencilLaws (Q : X → X → Prop) (e o f : X) : Prop :=
  ComplementLaws Q e o f ∧
  (∀ E A B C F, hp_axes Q e E → hp_axes Q e A → hp_axes Q e B → hp_axes Q e C → hp_axes Q e F →
    ((∃ r, LineCross Q e o (hp_det Q e o) E A B C F r) ↔
      ¬ hp_det Q e o E C B o ∧ ¬ hp_det Q e o E F A o)) ∧
  (∀ sign E p d A x B y C z F t r, hp_coords Q e o f E p → hs_pair Q e o sign E.1 p E.1 p d →
    ¬ SameRow Q d o → hp_coords Q e o f A x → hp_coords Q e o f B y →
    hp_coords Q e o f C z → hp_coords Q e o f F t →
    hs_pair Q e o sign E.1 p A.1 x o → hs_pair Q e o sign E.1 p B.1 y o →
    hs_pair Q e o sign E.1 p C.1 z o → hs_pair Q e o sign E.1 p F.1 t o →
    LineCross Q e o (hp_det Q e o) E A B C F r →
      Aligned Q e r ∧ ∀ s, PencilCross Q e o f sign E A B C F x y z t s ↔ am_star Q e o r s) ∧
  (∀ r s (left right : X → Prop), (Aligned Q e r ∧ ∀ z, left z ↔ am_star Q e o r z) →
    (Aligned Q e s ∧ ∀ z, right z ↔ am_star Q e o s z) → (r = s ↔ ∃ z, left z ∧ right z)) ∧
  (∀ r, Aligned Q e r → LineCross Q e o (hp_det Q e o) (e,o,o) (o,o,e) (o,e,o) (o,r,e) (o,e,e) r ∧
    ∃ z t, IntrinsicSum Q r f z ∧ IntrinsicSum Q e f t ∧
      ∀ sign s, PencilCross Q e o f sign (e,o,o) (o,o,e) (o,e,o) (o,r,e) (o,e,e) f e z t s ↔
        am_star Q e o r s) ∧
  (∃ i j z t, Turn Q e o i ∧ ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧
    LineCross Q e o (hp_det Q e o) (e,o,o) (o,o,e) (o,e,o) (o,i,e) (o,e,e) i ∧
    ∀ sign s, PencilCross Q e o f sign (e,o,o) (o,o,e) (o,e,o) (o,i,e) (o,e,e) f e z t s ↔
      s = j)

theorem pencil_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PencilLaws Q e o f := by
  refine ⟨complement_laws w pin,fun _ _ _ _ _ => cross_domain w pin,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => pencil_graph w pin,
    fun _ _ _ _ => pencil_compatible w pin,?_,pencil_turn w pin⟩
  intro r rr
  obtain ⟨z,rf⟩ := (an_group w).reversible.toProbeSum.total r f
  obtain ⟨t,ef⟩ := (an_group w).reversible.toProbeSum.total e f
  exact ⟨cross_chart w rr,z,t,rf,ef,fun sign _ => pencil_chart w pin sign rr rf ef⟩

theorem pencils_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectiveLaws Q e o f ∧
      BisectorLaws Q e o ∧ PencilLaws Q e o f ∧
      hs_member K L (ProjectiveLaws Q e o f ∧ BisectorLaws Q e o ∧ PencilLaws Q e o f) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proj := projective_laws w pin
  have bis := bisector_laws w pin
  have law := pencil_laws w pin
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,proj,bis,law,(hs_member_rule sol _).mp ⟨proj,bis,law⟩⟩

theorem pencil_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectiveLaws Q e o f ∧
      BisectorLaws Q e o ∧ PencilLaws Q e o f ∧
      hs_member K L (ProjectiveLaws Q e o f ∧ BisectorLaws Q e o ∧ PencilLaws Q e o f) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,pencils_from_datum h⟩

#print axioms ComplementLaws
#print axioms complement_laws
#print axioms pencil_graph
#print axioms pencil_compatible
#print axioms PencilLaws
#print axioms pencil_laws
#print axioms pencils_from_datum
#print axioms pencil_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
