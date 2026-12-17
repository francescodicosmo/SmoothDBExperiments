namespace SmoothDB

-- Terms

inductive Constant where
    | symbol : String → Constant
    | integer : Int → Constant
    | text : String → Constant
    deriving DecidableEq, Repr

inductive Variable where
  | named : String → Variable
  | anonymous : Nat → Variable
  deriving DecidableEq, Repr

inductive Term where
    | const : Constant → Term
    | var : Variable → Term
    deriving DecidableEq, Repr

-- Atoms, facts, and DBs

structure Predicate where
  name : String
  arity : Nat
  deriving DecidableEq, Repr

structure Atom where
    predicate : Predicate
    arguments : List Term
    arity_ok : arguments.length = predicate.arity
    deriving DecidableEq, Repr

def Term.IsGround : Term → Prop
    | .const _ => True
    | .var _ => False

def Atom.IsGround (a : Atom) : Prop :=
    ∀ t ∈ a.arguments, t.IsGround

abbrev Fact := {a : Atom // a.IsGround}

structure DB where
    facts : List Fact
    noDuplicates : facts.Nodup
    deriving Repr

-- Literals and queries

inductive Literal where
    | positive : Atom → Literal
    | negative : Atom → Literal
    deriving DecidableEq, Repr

def Atom.ContainsVar (a : Atom) (v : Variable) : Prop :=
  Term.var v ∈ a.arguments

def Literal.ContainsVar (l : Literal) (v : Variable) : Prop :=
  match l with
  | .positive a => a.ContainsVar v
  | .negative a => a.ContainsVar v

def Safeness (head : Option Atom) (body : List Literal) : Prop :=
    ∀ v : Variable, ((∃ a, head = some a ∧ a.ContainsVar v) ∨
    (∃ l ∈ body, l.ContainsVar v )) →
    ∃ a, Literal.positive a ∈ body ∧ a.ContainsVar v

structure Rule where
    head : Option Atom
    body : List Literal
    safe : Safeness head body
    deriving DecidableEq, Repr

structure Query where
    rules: List Rule
    deriving Repr

structure BooleanQuery where
    program : Query
    goal : Fact

end SmoothDB
