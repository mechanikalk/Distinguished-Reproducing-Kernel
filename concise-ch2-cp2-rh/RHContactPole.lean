import RHContactUnit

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


/-- The five steps of the evaluator carry a contact back to the
    unit column. A contact is enough to certify each live argument. -/
theorem contact_hit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (row : SameRow Q i e)
    (value : CalValue (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o x y a)
    (xy : Q x y) : Q a e := by
  obtain ⟨_,_,_,_,aq,it,qp,ty,px⟩ := value
  have p1 := contact_back sym zero px xy
  have p2 := contact_back sym zero ty (sym _ _ p1)
  have p3 := contact_back sym zero qp (sym _ _ p2)
  have p4 := contact_back sym zero it (sym _ _ p3)
  exact (rw_column sym row).mp (contact_back sym zero aq (sym _ _ p4))

/-- All contacts report an output of the marked cell.
    This is before any chart or inverse law has been built. -/
theorem contact_pole (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (fe : R f e) (run : Contact.Reproduce (Links L) e)
    (both : ∀ x y, Contact.Agree (Links L) e x y → Contact.Agree (Links L) f x y → Contact.Row (Links L) x y)
    (hit : Links L x y) (entry : L x y z) : L e e z := by
  obtain ⟨o,zo⟩ := contact_blank fixed single rot loop
  obtain ⟨i,ui,r,full,a,b,c,value,add,shift,inv⟩ := (fixed _ _ _).mpr entry
  have ie := contact_name fixed single unit loop ui
  have zr := (contact_full contact_sym zo rot).mp full
  have ae := contact_equal contact_sym loop rot fe both
    (contact_silent contact_sym loop zo rot fe run ie value.1)
    (contact_hit contact_sym zr ie value hit)
  have ee (k : X) : CalMove (Contact.Agree (Links L)) r k e e :=
    fun _ _ _ => Iff.rfl
  have ee' : CalValue (CalAxis (Contact.Agree (Links L))) (Contact.Agree (Links L)) i r e e a :=
    ⟨value.1,e,e,e,fun _ t _ => ae t,fun _ t _ => ie t,ee e,ee e,ee e⟩
  exact (fixed _ _ _).mp ⟨i,ui,r,full,a,b,c,ee',add,shift,inv⟩

theorem contact_constant (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (fe : R f e) (run : Contact.Reproduce (Links L) e)
    (both : ∀ x y, Contact.Agree (Links L) e x y → Contact.Agree (Links L) f x y → Contact.Row (Links L) x y)
    (row : ConstantRow L x i) : Origin (Links L) x := by
  intro t hit
  have h := contact_pole fixed single unit loop rot fe run both hit (row t)
  exact contact_forbid fixed single unit loop rot ⟨x,row⟩ h

/-- A reciprocal entry either names the blank row or excludes it.
    The second case uses compatibility of its multiplier at the blank. -/
theorem contact_recip (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (row : SameRow Q i e)
    (inv : CalRecip (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o c z) :
    SameRow Q z o ∨ ¬ Origin Q z := by
  rcases inv with ⟨_,zo⟩|⟨M,_,keep,oo,_,zi⟩
  · exact .inl (calibration_row.mp zo)
  right
  intro blank
  have ne : ¬ CalBlank (CalAxis (Contact.Agree Q)) e :=
    fun h => (contact_probe_blank sym zero rot e).mp h e loop
  have same : Contact.Agree Q e z o := fun t _ =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  exact zero e ((keep ne zi oo same e (.inl (fun _ => Iff.rfl))).mp ((row e).mpr loop))

/-- The exact reciprocal and constant rows decide contact on the
    actual table, even for a pair entered in the reverse order. -/
theorem contact_decide (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (fe : R f e) (run : Contact.Reproduce (Links L) e)
    (both : ∀ x y, Contact.Agree (Links L) e x y → Contact.Agree (Links L) f x y → Contact.Row (Links L) x y)
    (entry : L x y z) : Links L x y ∨ ¬ Links L x y := by
  obtain ⟨o,zo⟩ := contact_blank fixed single rot loop
  obtain ⟨i,ui,r,full,_,_,_,_,⟨_,probe,_⟩,_,inv⟩ := (fixed _ _ _).mpr entry
  have zr := (contact_full contact_sym zo rot).mp full
  rcases contact_recip contact_sym loop zr rot (contact_name fixed single unit loop ui) inv with row|nz
  · have out (t : X) := (fixed r t i).mp
      ⟨i,ui,r,full,(contact_neutral full probe i t).1⟩
    exact .inl (.inl ⟨z,i,entry,fun t => contact_replace fixed (am_rev row) (out t)⟩)
  right
  intro hit
  have ez := contact_pole fixed single unit loop rot fe run both hit entry
  obtain ⟨a,b,ea,ab⟩ := loop.elim id id
  have oa := contact_constant fixed single unit loop rot fe run both ab
  exact nz (fun t h => oa t ((single ez ea t).mp h))

#print axioms contact_hit
#print axioms contact_pole
#print axioms contact_constant
#print axioms contact_recip
#print axioms contact_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
