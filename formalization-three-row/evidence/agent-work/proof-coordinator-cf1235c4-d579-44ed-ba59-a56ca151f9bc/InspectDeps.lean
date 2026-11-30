import Lean
import FoulkesThreeRow.TrivialInductionCosetPermutation
import FoulkesThreeRow.ComplexSpechtModule
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.ComplexCharacterFrobeniusReciprocity
import FoulkesThreeRow.ThreeVariableSchurSpecialization
import FoulkesThreeRow.FoulkesPermutationModule
import FoulkesThreeRow.QIntegerProductDecomposition
import FoulkesThreeRow.FoulkesFrobeniusCharacteristic
import FoulkesThreeRow.MackeyDoubleCosetMultiplicity
import FoulkesThreeRow.ParabolicIntersectionMatrices
import FoulkesThreeRow.TwoRowRectangleChainDecomposition
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
import FoulkesThreeRow.WeylAlternation
import FoulkesThreeRow.KohTreeExpansion
import FoulkesThreeRow.MarkedKohTreePairs
import FoulkesThreeRow.UnorderedCoordinatePairGeneratingFunction
import FoulkesThreeRow.QIntegerProductMarkingIdentity
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.GaussianRationalIdentities
import FoulkesThreeRow.SwapDifferenceCancellation
import FoulkesThreeRow.GaussianSimplification
import FoulkesThreeRow.GaussianProductMultiplicity
import FoulkesThreeRow.RepeatedWeightCounterexample
import FoulkesThreeRow.BlockSizeFourPairCount
import FoulkesThreeRow.PositiveCountingRule

open Lean Elab Command

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous

partial def walkBoundary (env : Environment) (home : Name) (todo : List Name)
    (seen : NameSet := {}) (boundary : NameSet := {}) : NameSet × NameSet :=
  match todo with
  | [] => (seen, boundary)
  | n :: rest =>
    if seen.contains n then walkBoundary env home rest seen boundary
    else
      let seen := seen.insert n
      if moduleOf env n != home then walkBoundary env home rest seen (boundary.insert n)
      else
        let children := (env.find? n).map (fun ci =>
          (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).toList)
        walkBoundary env home (children.getD [] ++ rest) seen boundary

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ids := ["TrivialInductionCosetPermutation", "ComplexSpechtModule", "GaussianRectangleEnumeration", "KohTreeType", "ComplexCharacterFrobeniusReciprocity", "ThreeVariableSchurSpecialization", "FoulkesPermutationModule", "QIntegerProductDecomposition", "FoulkesFrobeniusCharacteristic", "MackeyDoubleCosetMultiplicity", "ParabolicIntersectionMatrices", "TwoRowRectangleChainDecomposition", "ThirdWeightPolynomials", "SixTermWeylExpansion", "UnorderedIntersectionTripleWeights", "WeylAlternation", "KohTreeExpansion", "MarkedKohTreePairs", "UnorderedCoordinatePairGeneratingFunction", "QIntegerProductMarkingIdentity", "LowThirdWeightFormulas", "RepeatedThirdWeightCorrection", "GaussianRationalIdentities", "SwapDifferenceCancellation", "GaussianSimplification", "GaussianProductMultiplicity", "RepeatedWeightCounterexample", "BlockSizeFourPairCount", "PositiveCountingRule"]
  for id in ids do
    let n := Name.mkSimple id
    let some info := env.find? n | throwError "missing {n}"
    let some value := info.value? (allowOpaque := true) | throwError "hidden value for {n}"
    let home := moduleOf env n
    let (tv, tb) := walkBoundary env home info.type.getUsedConstants.toList
    let (pv, pb) := walkBoundary env home value.getUsedConstants.toList
    let records (b : NameSet) := b.toArray.map (fun k => (k.toString, (moduleOf env k).toString))
    let localIn (s : NameSet) := s.toArray.filterMap (fun k => if moduleOf env k == home then some k.toString else none)
    logInfo ("DEPS:" ++ (Json.mkObj [("id", toJson id), ("statement", toJson (records tb)),
      ("proof", toJson (records pb)), ("localStatement", toJson (localIn tv)),
      ("localProof", toJson (localIn pv))]).compress)

#print axioms TrivialInductionCosetPermutation
#print axioms ComplexSpechtModule
#print axioms GaussianRectangleEnumeration
#print axioms KohTreeType
#print axioms ComplexCharacterFrobeniusReciprocity
#print axioms ThreeVariableSchurSpecialization
#print axioms FoulkesPermutationModule
#print axioms QIntegerProductDecomposition
#print axioms FoulkesFrobeniusCharacteristic
#print axioms MackeyDoubleCosetMultiplicity
#print axioms ParabolicIntersectionMatrices
#print axioms TwoRowRectangleChainDecomposition
#print axioms ThirdWeightPolynomials
#print axioms SixTermWeylExpansion
#print axioms UnorderedIntersectionTripleWeights
#print axioms WeylAlternation
#print axioms KohTreeExpansion
#print axioms MarkedKohTreePairs
#print axioms UnorderedCoordinatePairGeneratingFunction
#print axioms QIntegerProductMarkingIdentity
#print axioms LowThirdWeightFormulas
#print axioms RepeatedThirdWeightCorrection
#print axioms GaussianRationalIdentities
#print axioms SwapDifferenceCancellation
#print axioms GaussianSimplification
#print axioms GaussianProductMultiplicity
#print axioms RepeatedWeightCounterexample
#print axioms BlockSizeFourPairCount
#print axioms PositiveCountingRule
