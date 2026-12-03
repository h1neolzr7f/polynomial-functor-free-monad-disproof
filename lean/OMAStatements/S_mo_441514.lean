import Mathlib

/-! Source: https://mathoverflow.net/questions/441514 -/

namespace OMA.S_mo_441514

/-- The shapes and input positions of a polynomial endofunctor on sets. -/
structure Signature where
  Shape : Type
  Pos : Shape → Type

def Signature.Obj (P : Signature) (X : Type) : Type :=
  Σ s : P.Shape, P.Pos s → X

def Signature.map (P : Signature) {X Y : Type} (f : X → Y) :
    P.Obj X → P.Obj Y := fun ⟨s, inputs⟩ => ⟨s, f ∘ inputs⟩

/-- The free monad on a polynomial functor, represented by its well-founded terms. -/
inductive Term (P : Signature) (X : Type) where
  | leaf : X → Term P X
  | node (s : P.Shape) : (P.Pos s → Term P X) → Term P X

def Term.subst {P : Signature} {X Y : Type} (f : X → Term P Y) :
    Term P X → Term P Y
  | .leaf x => f x
  | .node s args => .node s fun i => subst f (args i)

def Term.lift {P : Signature} {X : Type} : P.Obj X → Term P X :=
  fun ⟨s, args⟩ => .node s fun i => .leaf (args i)

/-- A monad with a specified polynomial underlying functor. -/
structure PolyMonad (P : Signature) where
  pure : {X : Type} → X → P.Obj X
  bind : {X Y : Type} → P.Obj X → (X → P.Obj Y) → P.Obj Y
  pure_bind : ∀ {X Y} (x : X) (f : X → P.Obj Y), bind (pure x) f = f x
  bind_pure : ∀ {X} (a : P.Obj X), bind a pure = a
  bind_assoc : ∀ {X Y Z} (a : P.Obj X) (f : X → P.Obj Y) (g : Y → P.Obj Z),
    bind (bind a f) g = bind a (fun x => bind (f x) g)
  bind_map : ∀ {X Y} (a : P.Obj X) (f : X → Y),
    bind a (pure ∘ f) = P.map f a

def Term.interpret {P : Signature} (M : PolyMonad P) {X : Type} : Term P X → P.Obj X
  | .leaf x => M.pure x
  | .node s args => M.bind (⟨s, id⟩ : P.Obj (P.Pos s)) fun i => interpret M (args i)

/-- There is a monad isomorphism with a polynomial free monad. -/
def IsFree {P : Signature} (M : PolyMonad P) : Prop :=
  ∃ Q : Signature, ∃ e : (X : Type) → P.Obj X ≃ Term Q X,
    (∀ (X : Type) (x : X), e X (M.pure x) = .leaf x) ∧
    (∀ (X Y : Type) (a : P.Obj X) (f : X → P.Obj Y),
      e Y (M.bind a f) = Term.subst (fun x => e Y (f x)) (e X a))

def HasQuine {P : Signature} (M : PolyMonad P) : Prop :=
  ∃ beta : (X : Type) → P.Obj X → Term P X,
    (∀ (X Y : Type) (f : X → Y) (v : P.Obj X),
      beta Y (P.map f v) = Term.subst (Term.leaf ∘ f) (beta X v)) ∧
    (∀ (X : Type) (v : P.Obj X), (beta X v).interpret M = v) ∧
    (∃ (X : Type) (v : P.Obj X), beta X v ≠ Term.lift v)

/-- A nontrivial natural section of the evaluation map forces freeness. -/
theorem main : ∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M := by sorry

end OMA.S_mo_441514
