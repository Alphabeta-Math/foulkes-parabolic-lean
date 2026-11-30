import FoulkesBranching.PolynomialFiniteDifferenceIdentity
open Finset Polynomial

theorem NativeSignedDifferenceReviewed {R : Type*} [CommRing R]
    (P : Polynomial R) (n : Nat) (hn : P.natDegree ≤ n) :
    ∑ i ∈ Finset.range (n+1), (-1 : R)^(n-i)*(n.choose i : R)*P.eval (i : R) =
      (n.factorial : R)*P.coeff n := by
  exact FoulkesBranchingProbe.signed_binomial_eval P n hn

theorem NativeAlternatingDifferenceReviewed {R : Type*} [CommRing R]
    (P : Polynomial R) (n : Nat) (hn : P.natDegree ≤ n) :
    ∑ i ∈ Finset.range (n+1), (-1 : R)^i*(n.choose i : R)*P.eval (i : R) =
      (-1 : R)^n*(n.factorial : R)*P.coeff n := by
  exact FoulkesBranchingProbe.alternating_binomial_eval P n hn
#print axioms NativeSignedDifferenceReviewed
#print axioms NativeAlternatingDifferenceReviewed
