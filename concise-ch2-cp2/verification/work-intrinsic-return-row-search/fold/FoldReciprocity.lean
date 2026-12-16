import SignedExactMiddle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o : X}

/-- Test reciprocity only for contacts arriving on the reference line.
    An outgoing neighbor of the reference can turn onto that line.
    Exchange supplies the return move needed to turn every point,
    before symmetry or a transverse witness is available. -/
theorem hs_local_reciprocity :
    hs_exact_local Q e o ↔
      (∀ a, Aligned Q e a → ∀ b, Q b a → Q a b) ∧ Origin Q o ∧
      (∃ x y, Aligned Q x y ∧ Q x y) ∧
      (∀ t, Q e t → ∃ a V, Bridge Q Q V ∧ V t a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
        H x u → A u y → A x v → H v z → z=y) ∧
      ∃ G, hs_col_action Q G ∧ G o e := by
  constructor
  · rintro ⟨sym,zero,hit,turn,root,swap,move⟩
    exact ⟨fun a _ b => sym b a,zero,hit,fun t et => turn t (sym e t et),root,swap,move⟩
  rintro ⟨flip,zero,⟨i,j,ij,hit⟩,turn,root,swap,G,g,oe⟩
  have test := hs_rectangle_single (hs_exact_exchange_joint zero root swap).2
  have access (a : X) (ea : Aligned Q e a) := hs_orbit_axes zero test ea
  have pin := (hs_axis_product_laws zero access swap).1
  have off : ¬ ∀ y, Aligned Q e y := fun all =>
    zero j (((hs_axis_direction zero pin access).mp all i) ▸ hit)
  have place (x : X) : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    obtain ⟨r,rx⟩ := g.2.1 x
    have fan := (g.2.2 oe oe rx).mp ((hs_col_pivot zero).mpr (hs_col_blank zero r))
    rcases hs_col_read.mp fan with ⟨_,ex,_⟩|⟨t,et,_,xt⟩
    · exact ⟨x,Eq,⟨fun u => ⟨u,rfl⟩,fun v => ⟨v,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,ex⟩
    obtain ⟨a,D,d,ta,ea⟩ := turn t et
    obtain ⟨b,xb⟩ := d.left x
    have ab := flip a ea b ((d.edge xb ta).mp xt)
    obtain ⟨H,J,p,ha⟩ := (access a ea).resolve_left (fun row => zero b ((row b).mpr ab))
    obtain ⟨c,ce⟩ := p.1.2.1 e
    obtain ⟨A,B,m,ec⟩ := rw_motion_return (fun {_} => access _) off p ce
    obtain ⟨w,aw⟩ := m.1.1 a
    have we := swap A B H J m p e c e a w (.inl rfl) ec ce ha aw
    subst w
    obtain ⟨v,bv⟩ := m.2.1.1 b
    obtain ⟨u,V,h,vu,eu⟩ := turn v (m.2.2 aw bv ab)
    obtain ⟨y,by'⟩ := h.left b
    have uy := (ir_aligned h vu by').mp (total_aligned_flip (m.2.1.aligned bv))
    obtain ⟨_,_,k,ku⟩ := (access u eu).resolve_left (fun row => by
      obtain ⟨z,ez⟩ := h.left e
      have uz := flip u eu z ((h.edge ez vu).mp (m.2.2 aw bv ab))
      exact zero z ((row z).mpr uz))
    exact ⟨y,_,bridge_chain d h,⟨b,xb,by'⟩,
      total_aligned_flip ((k.1.2.2 ku y).mpr (total_aligned_flip uy))⟩
  have sym (x y : X) (xy : Q x y) : Q y x := by
    obtain ⟨a,D,d,ya,ea⟩ := place y
    obtain ⟨b,xb⟩ := d.left x
    exact (d.edge ya xb).mpr (flip a ea b ((d.edge xb ya).mp xy))
  exact ⟨sym,zero,⟨i,j,ij,hit⟩,fun t _ => place t,root,swap,G,g,oe⟩

#print axioms hs_local_reciprocity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
