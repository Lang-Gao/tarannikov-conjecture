import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section
open scoped Classical
open Module
namespace Tarannikov

abbrev F := ZMod 2
abbrev Form (V : Type) [AddCommGroup V] [Module F V] := Module.Dual F V

variable {V : Type} [AddCommGroup V] [Module F V]

def char (u : Form V) (x : V) : ℤ := if u x = 0 then 1 else -1
def sgn (z : ℤ) : ℤ := if 0 < z then 1 else -1
def supp (a : V → ℤ) : Set V := {x | x ≠ 0 ∧ a x ≠ 0}

def kill (a : V → ℤ) (p : V) (u : Form V) : Prop :=
  u p = 0 ∧ ∀ x, u x ≠ 0 → a (x + p) = -sgn (a p) * a x

def rnk (s : Set V) := finrank F (Submodule.span F s)

def walsh [Fintype V] (a : V → ℤ) (u : Form V) : ℤ := ∑ x, a x * char u x

def Flat [Fintype V] (a : V → ℤ) (m : ℤ) := ∀ u : Form V, |walsh a u| = m

def cell (T : Submodule F V) (u : Form V) : Set (Form V) :=
  {v | ∀ t ∈ T, v t = u t}

end Tarannikov
