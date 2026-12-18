import RHContactSeed
import RHContactCorner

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
variable {H G A B U V R S N T : X → X → Prop}


/-- The converse needs no predetermined choice of transverse mark.
    Its movement is supplied by the solution itself. -/
theorem contact_directions (s : rax_solution Q e K L) (loop : Q e e) :
    DirectionTests Q e := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨f,R,N,⟨_,zero,_,rot,fe,slide,oe,_,turn⟩,_⟩ := hs_frame_supply w
  obtain ⟨j,ej⟩ := rot.1.left e
  have run := ((repeat_support loop).mp ⟨K,L,s⟩).1
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off w.1 nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨w.1,loop,run,?_,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun _ _ h _ a => rot.2 _ _ h _ (frame_direction.mp a),contact_joint w loop rot fe,?_,?_⟩
  · intro x
    obtain ⟨a,v,_⟩ := ap_total w x e
    have move := (calibration_left w (ap_scalar w v.1)).mpr v
    have ax := (calibration_move w).mp move ne
    exact ⟨a,frame_direction.mpr v.1,
      (frame_directional w.1).mpr (fun t et => (ax t et).symm)⟩
  · obtain ⟨y,fy⟩ := slide.toParallel.total f
    have fo : Same Q e f o := fun t et =>
      ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
    exact ⟨N,y,⟨slide.toParallel.total,
      fun nk xu yv => (slide.toParallel.compare nk xu yv).mp,slide.along⟩,
      fy,((slide.toParallel.compare ne fy oe).mp fo e (.inl rfl)).mpr loop⟩
  intro x xe
  obtain ⟨a,V,d,xa,ea⟩ := turn x xe
  obtain ⟨i,ei⟩ := d.left e
  have quiet := hs_axis_quiet w.1 rot fe zero
    (hs_closure_axes zero w.1 (repeat_closure w.1 loop run)) off ea
  refine ⟨V,V,a,i,contact_transport d,xa,ei,(d.edge xa ei).mp xe,?_⟩
  intro t ft at'
  obtain ⟨u,fu,au⟩ := rw_hit w.1 (rw_line.mpr (frame_direction.mp ft)) at'
  exact quiet u fu au

theorem contact_direction_iff :
    DirectionTests Q e ↔ Q e e ∧ ∃ K L, rax_solution Q e K L := by
  refine ⟨fun h => ⟨h.2.1,hs_frame_support.mp (contact_frame h)⟩,?_⟩
  rintro ⟨loop,_,_,s⟩
  exact contact_directions s loop

/-- The two tests concern different inputs. For a fixed proposed
    second table, require its own agreement and exact recovery. -/
theorem contact_link_iff :
    ContactTests L e ↔
      DirectionTests (Links L) e ∧ hs_unit L e ∧
      (∀ i, hs_unit L i → Contact.Row (Links L) e i) ∧
      (∀ x y z, RecoverSecond L x y z ↔ L x y z) := by
  constructor
  · intro h
    have s := contact_from_tests h
    exact ⟨contact_directions s (hs_face_order s).2,(hs_common_unit s).2.mpr am_refl,
      fun _ hi => (hs_common_unit s).2.mp hi,(calibration_one s (.inr rfl)).2⟩
  rintro ⟨test,unit,coherent,fixed⟩
  obtain ⟨K,V,s⟩ := ((contact_direction_iff.mp test).2)
  have read (k x y : X) :
      Contact.Agree (Links L) k x y ↔ Contact.Agree (Links L) k x y := Iff.rfl
  have canon {i} (ui : hs_unit L i) :=
    (calibration_return s read (calibration_row.mpr (coherent i ui))).2
  have eq (x y z : X) : L x y z ↔ V x y z :=
    (fixed _ _ _).symm.trans ⟨fun ⟨_,ui,h⟩ => (canon ui x y z).mp h,
      fun h => ⟨e,unit,(canon unit x y z).mpr h⟩⟩
  exact contact_tests (hs_replace_tables s (fun _ _ _ => Iff.rfl) eq)

#print axioms contact_directions
#print axioms contact_direction_iff
#print axioms contact_link_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
