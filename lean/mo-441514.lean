import OMAStatements.S_mo_441514

-- Problem: Can a non-free monad have a non-trivial quine? (MathOverflow 441514)
-- Disproof: Consider the writer polynomial monad P.Obj X = Bool × X for the
-- two-element idempotent monoid (Bool, ||, false). Mapping pure values
-- ⟨false, args⟩ to Term.leaf (args ()) gives a nontrivial natural section
-- (a quine), while M is not free because P.Obj Empty is empty and P.Obj Unit
-- has cardinality 2, whereas any Term Q Unit with Term Q Empty empty has
-- cardinality 1 (if Q.Shape is empty) or is infinite (if Q.Shape is nonempty).
-- Credit: @h1neolzr7f

namespace OMA.Mo441514Disproof

open OMA.S_mo_441514

private abbrev P : Signature where
  Shape := Bool
  Pos _ := Unit

private lemma obj_ext {X : Type} {a b : P.Obj X} (h1 : a.1 = b.1) (h2 : a.2 () = b.2 ()) :
    a = b := by
  cases a with
  | mk ba fa =>
    cases b with
    | mk bb fb =>
      dsimp only at h1 h2
      subst h1
      congr
      funext u
      cases u
      exact h2

private def M : PolyMonad P where
  pure x := ⟨false, fun _ => x⟩
  bind a f := ⟨a.1 || (f (a.2 ())).1, (f (a.2 ())).2⟩
  pure_bind := by
    intro X Y x f
    apply obj_ext
    · simp
    · rfl
  bind_pure := by
    intro X a
    apply obj_ext
    · simp
    · rfl
  bind_assoc := by
    intro X Y Z a f g
    apply obj_ext
    · simp [Bool.or_assoc]
    · rfl
  bind_map := by
    intro X Y a f
    cases a with
    | mk b args =>
      apply obj_ext
      · cases b <;> rfl
      · rfl

private def beta (X : Type) : P.Obj X → Term P X
  | ⟨false, args⟩ => .leaf (args ())
  | ⟨true, args⟩ => .node true (fun _ => .leaf (args ()))

private lemma hasQuine_M : HasQuine M := by
  refine ⟨beta, ?_, ?_, ?_⟩
  · intro X Y f v
    cases v with
    | mk b args =>
      cases b <;> rfl
  · intro X v
    cases v with
    | mk b args =>
      cases b
      · apply obj_ext <;> rfl
      · apply obj_ext
        · change (true || false) = true
          rfl
        · rfl
  · refine ⟨Unit, ⟨false, fun _ => ()⟩, ?_⟩
    intro h
    cases h

private def tower (Q : Signature) (s : Q.Shape) : ℕ → Term Q Unit
  | 0 => .leaf ()
  | n + 1 => .node s (fun _ => tower Q s n)

private lemma tower_injective (Q : Signature) (s : Q.Shape) (p : Q.Pos s) :
    Function.Injective (tower Q s) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n' => cases h
  | succ m' ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n' =>
      simp only [tower] at h
      injection h with _ hargs
      have hmn : tower Q s m' = tower Q s n' := congrFun hargs p
      exact congrArg Nat.succ (ih hmn)

private lemma not_isFree_M : ¬ IsFree M := by
  rintro ⟨Q, e, _, _⟩
  have hEmpty : IsEmpty (Term Q Empty) :=
    ⟨fun t => (((e Empty).symm t).2 ()).elim⟩
  by_cases hShape : Nonempty Q.Shape
  · rcases hShape with ⟨s⟩
    have hPos : Nonempty (Q.Pos s) := by
      by_contra hno
      have hEmptyPos : IsEmpty (Q.Pos s) := not_nonempty_iff.mp hno
      exact hEmpty.false (.node s fun i => (hEmptyPos.false i).elim)
    rcases hPos with ⟨p⟩
    have hinj := tower_injective Q s p
    let a0 := (e Unit).symm (tower Q s 0)
    let a1 := (e Unit).symm (tower Q s 1)
    let a2 := (e Unit).symm (tower Q s 2)
    have h01 : a0 ≠ a1 := fun h => by
      have := hinj ((e Unit).symm.injective h)
      omega
    have h02 : a0 ≠ a2 := fun h => by
      have := hinj ((e Unit).symm.injective h)
      omega
    have h12 : a1 ≠ a2 := fun h => by
      have := hinj ((e Unit).symm.injective h)
      omega
    have hb01 : a0.1 ≠ a1.1 := fun h => h01 (obj_ext h rfl)
    have hb02 : a0.1 ≠ a2.1 := fun h => h02 (obj_ext h rfl)
    have hb12 : a1.1 ≠ a2.1 := fun h => h12 (obj_ext h rfl)
    cases h0 : a0.1 <;> cases h1 : a1.1 <;> cases h2 : a2.1 <;>
      first
      | exact hb01 (h0.trans h1.symm)
      | exact hb02 (h0.trans h2.symm)
      | exact hb12 (h1.trans h2.symm)
  · have hEmptyShape : IsEmpty Q.Shape := not_nonempty_iff.mp hShape
    have hSub : ∀ t1 t2 : Term Q Unit, t1 = t2 := by
      intro t1 t2
      cases t1 with
      | leaf u1 =>
        cases t2 with
        | leaf u2 => cases u1; cases u2; rfl
        | node s _ => exact (hEmptyShape.false s).elim
      | node s _ => exact (hEmptyShape.false s).elim
    have heq : (⟨false, fun _ => ()⟩ : P.Obj Unit) = ⟨true, fun _ => ()⟩ :=
      (e Unit).injective (hSub _ _)
    cases heq

theorem disproof_proof : ¬ (∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M) := by
  intro hmain
  exact not_isFree_M (hmain P M hasQuine_M)

end OMA.Mo441514Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) :=
  OMA.Mo441514Disproof.disproof_proof
