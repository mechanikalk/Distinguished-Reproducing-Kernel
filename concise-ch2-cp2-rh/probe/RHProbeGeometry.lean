import RHProbeRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Only existence of one common reading is used to find a blank. -/
theorem probe_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))

/-- A silent return along any live silent direction preserves
    the whole row. All silent points lie on that direction. -/
theorem probe_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (ft : Q f t) (quiet : ∀ b, Contact.A Q k b → ¬ Q f b) :
    ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q k b → ¬ Q x b := by
  intro x
  constructor
  · exact fun fx b kb => echo_quiet sym p ft quiet fx kb
  intro miss
  obtain ⟨v,h⟩ := cells f t x ft
  have fv := exact_axis sym ft h
  have row := probe_row sym p ks cells test miss (fun _ kb => echo_quiet sym p ft quiet fv kb)
    (fun r => test f x v r quiet miss h)
  exact frame_direction.mpr (am_along (frame_direction.mp fv) (am_rev row))

/-- Compare e with the blank, then the resulting reference with the blank. -/
theorem probe_polar (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨f,s,fs,same,test⟩ := equalize e o
  have left := probe_line sym p fs cells test et (fun b fb eb => zero b ((same b fb).mp eb))
  obtain ⟨g,u,gu,other,check⟩ := equalize f o
  have right := probe_line sym p gu cells check fs (fun b gb fb => zero b ((other b gb).mp fb))
  have eg := (left g).mpr (fun b fb gb => (right b).mp fb g (.inl am_refl) (sym _ _ gb))
  have dirs := echo_line sym p et eg gu
  exact ⟨f,s,fs,fun x => ⟨left x,
    (right x).trans ⟨fun h i ei => h i ((dirs i).mp ei), fun h i gi => h i ((dirs i).mpr gi)⟩⟩⟩

/-- Off a common direction, a shared reading cannot be blank. -/
theorem probe_join (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,s,ks,same,test⟩ := equalize a b
  obtain ⟨v,h⟩ := cells k s a ks
  rcases echo_cases sym p ks v with z|⟨l,vl⟩
  · rcases echo_cases sym p ks a with blank|⟨u,au⟩
    · exact (off (.inr (fun ⟨i,ai,_⟩ => blank i ai))).elim
    have quiet (i : X) (ki : Contact.A Q k i) (ai : Q a i) := z i ((h.1 i ki).mp ai)
    exact (off ((probe_line sym p ks cells test au quiet b).mpr
      (fun i ki bi => quiet i ki ((same i ki).mpr bi)))).elim
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vl
  have kt := (dir k).mp (exact_axis sym ks h)
  have at' := (h.1 t kt).mpr vt
  exact ⟨t,at',(same t kt).mp at'⟩

/-- The unmarked part precedes the unit law and uses no uniqueness
    of a direction of agreement. -/
theorem probe_geometry (ij : Q i j) (h : (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧ (∃ o, Origin Q o) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ e t, Q e t → ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) := by
  obtain ⟨⟨x,y,miss⟩,cells,equalize⟩ := h
  obtain ⟨r,comm,project⟩ := (exact_cells ij).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have exists_read (a b : X) : ∃ k t, Q k t ∧ Contact.Agree Q k a b := by
    obtain ⟨k,t,kt,ab,_⟩ := equalize a b
    exact ⟨k,t,kt,ab⟩
  obtain ⟨o,zero⟩ := probe_blank sym p ij project exists_read miss
  exact ⟨r,comm,⟨o,zero⟩,project,probe_join sym p cells equalize,
    fun _ _ et => probe_polar sym p cells equalize zero et⟩

#print axioms probe_blank
#print axioms probe_line
#print axioms probe_polar
#print axioms probe_join
#print axioms probe_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
