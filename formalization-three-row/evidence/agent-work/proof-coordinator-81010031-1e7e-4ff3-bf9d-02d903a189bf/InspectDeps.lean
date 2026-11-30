import Lean
import FoulkesThreeRow.TrivialInductionCosetPermutation
import FoulkesThreeRow.ComplexSpechtModule
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.ComplexCharacterFrobeniusReciprocity
import FoulkesThreeRow.ThreeVariableSchurSpecialization
import FoulkesThreeRow.FoulkesPermutationModule
import FoulkesThreeRow.QIntegerProductDecomposition
import FoulkesThreeRow.MackeyDoubleCosetMultiplicity
import FoulkesThreeRow.ParabolicIntersectionMatrices
import FoulkesThreeRow.TwoRowRectangleChainDecomposition
import FoulkesThreeRow.KohTreeExpansion
import FoulkesThreeRow.MarkedKohTreePairs
import FoulkesThreeRow.QIntegerProductMarkingIdentity
import FoulkesThreeRow.FoulkesFrobeniusCharacteristic
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.UnorderedCoordinatePairGeneratingFunction
import FoulkesThreeRow.WeylAlternation
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.GaussianRationalIdentities
import FoulkesThreeRow.SwapDifferenceCancellation
import FoulkesThreeRow.RepeatedWeightCounterexample
import FoulkesThreeRow.GaussianSimplification
import FoulkesThreeRow.GaussianProductMultiplicity
import FoulkesThreeRow.PositiveCountingRule
import FoulkesThreeRow.BlockSizeFourPairCount

open Lean Elab Command

def ownerModule (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous

partial def boundary (env : Environment) (home : Name) (todo : List Name)
    (visited : NameSet := {}) (out : NameSet := {}) : NameSet × NameSet :=
  match todo with
  | [] => (visited, out)
  | n :: rest =>
    if visited.contains n then boundary env home rest visited out
    else
      let visited := visited.insert n
      if ownerModule env n != home then boundary env home rest visited (out.insert n)
      else
        let children := (env.find? n).map (fun ci =>
          (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).toList)
        boundary env home (children.getD [] ++ rest) visited out

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ids := ["TrivialInductionCosetPermutation", "ComplexSpechtModule", "GaussianRectangleEnumeration", "KohTreeType", "ComplexCharacterFrobeniusReciprocity", "ThreeVariableSchurSpecialization", "FoulkesPermutationModule", "QIntegerProductDecomposition", "MackeyDoubleCosetMultiplicity", "ParabolicIntersectionMatrices", "TwoRowRectangleChainDecomposition", "KohTreeExpansion", "MarkedKohTreePairs", "QIntegerProductMarkingIdentity", "FoulkesFrobeniusCharacteristic", "ThirdWeightPolynomials", "UnorderedIntersectionTripleWeights", "SixTermWeylExpansion", "UnorderedCoordinatePairGeneratingFunction", "WeylAlternation", "LowThirdWeightFormulas", "RepeatedThirdWeightCorrection", "GaussianRationalIdentities", "SwapDifferenceCancellation", "RepeatedWeightCounterexample", "GaussianSimplification", "GaussianProductMultiplicity", "PositiveCountingRule", "BlockSizeFourPairCount"]
  for id in ids do
    let n := Name.mkSimple id
    let some info := env.find? n | throwError "missing declaration {n}"
    let some value := info.value? (allowOpaque := true) | throwError "missing value {n}"
    let home := ownerModule env n
    let (_, tb) := boundary env home info.type.getUsedConstants.toList
    let (pv, pb) := boundary env home value.getUsedConstants.toList
    let records (b : NameSet) := b.toArray.map (fun k => (k.toString, (ownerModule env k).toString))
    let localProof := pv.toArray.filterMap (fun k => if ownerModule env k == home then some k.toString else none)
    logInfo ("DEPS:" ++ (Json.mkObj [("id", toJson id), ("statement", toJson (records tb)),
      ("proof", toJson (records pb)), ("localProof", toJson localProof)]).compress)

#print axioms TrivialInductionCosetPermutation
#print axioms ComplexSpechtModule
#print axioms GaussianRectangleEnumeration
#print axioms KohTreeType
#print axioms ComplexCharacterFrobeniusReciprocity
#print axioms ThreeVariableSchurSpecialization
#print axioms FoulkesPermutationModule
#print axioms QIntegerProductDecomposition
#print axioms MackeyDoubleCosetMultiplicity
#print axioms ParabolicIntersectionMatrices
#print axioms TwoRowRectangleChainDecomposition
#print axioms KohTreeExpansion
#print axioms MarkedKohTreePairs
#print axioms QIntegerProductMarkingIdentity
#print axioms FoulkesFrobeniusCharacteristic
#print axioms ThirdWeightPolynomials
#print axioms UnorderedIntersectionTripleWeights
#print axioms SixTermWeylExpansion
#print axioms UnorderedCoordinatePairGeneratingFunction
#print axioms WeylAlternation
#print axioms LowThirdWeightFormulas
#print axioms RepeatedThirdWeightCorrection
#print axioms GaussianRationalIdentities
#print axioms SwapDifferenceCancellation
#print axioms RepeatedWeightCounterexample
#print axioms GaussianSimplification
#print axioms GaussianProductMultiplicity
#print axioms PositiveCountingRule
#print axioms BlockSizeFourPairCount
