import Lean
import Lean.Util.FoldConsts
import FoulkesBranching.RisingFactorial
import FoulkesBranching.VandermondeIdentity
import FoulkesBranching.FiniteDimensionalSlTwoRepresentations
import FoulkesBranching.PolynomialFiniteDifferenceIdentity
import FoulkesBranching.WeylRootPowerOverlapTransfer
import FoulkesBranching.InitialLeviHighestLine
import FoulkesBranching.IrreducibleSuTwoMomentsAndOverlap
import FoulkesBranching.IrreducibleSuTwoMomentPolynomial
import FoulkesBranching.RisingFactorialRatioPolynomial
import FoulkesBranching.SuTwoMomentIdentity
import FoulkesBranching.AdmissibleBranchParameters
import FoulkesBranching.MolevNormalizedLowererHighestness
import FoulkesBranching.MolevCapelliRaiseLowerEvaluation
import FoulkesBranching.MolevCapelliScalarAction
import FoulkesBranching.BranchingRaisingCoefficient
import FoulkesBranching.BranchingSquaredNorm
import FoulkesBranching.BranchingStepNormRatio
import FoulkesBranching.RootStringNormMoments
import FoulkesBranching.BranchingMomentDerivative
import FoulkesBranching.RootPowerLeviHighestVectors
import FoulkesBranching.InitialWeylRootPowerOverlap
import FoulkesBranching.RankFourUnitVectorOverlap
import FoulkesBranching.RootPowerBranchingNonvanishing
import FoulkesBranching.AdmissibleBranchingOverlapNonvanishing

open Lean

def auditModule (env : Environment) (name : Name) : Name :=
  (env.getModuleIdxFor? name).map (fun i => env.allImportedModuleNames[i.toNat]!) |>.getD Name.anonymous

def auditPrint (env : Environment) (name : Name) : String :=
  s!"{auditModule env name}|{name}"

partial def auditRefs (env : Environment) (owner : Name) (todo : List Name)
    (seen refs locals : NameSet) : NameSet × NameSet := Id.run do
  match todo with
  | [] => return (refs, locals)
  | name :: rest =>
    if seen.contains name then return auditRefs env owner rest seen refs locals
    let seen := seen.insert name
    if auditModule env name == owner then
      let some ci := env.find? name | return auditRefs env owner rest seen refs locals
      let more := ci.type.getUsedConstants.toList ++
        ((ci.value? true).map (fun e : Expr => e.getUsedConstants.toList)).getD []
      return auditRefs env owner (more ++ rest) seen refs (locals.insert name)
    return auditRefs env owner rest seen (refs.insert name) locals

def auditSet (env : Environment) (tag : String) (refs : NameSet) : String :=
  String.intercalate "\n" (refs.toList.map (fun name => s!"{tag}|{auditPrint env name}"))

def auditEndpoint (env : Environment) (name : Name) : String := Id.run do
  let some ci := env.find? name | return s!"MISSING|{name}"
  let own := auditModule env name
  let some value := ci.value? true | return s!"NOVALUE|{name}|{own}"
  let (tr, tl) := auditRefs env own ci.type.getUsedConstants.toList {} {} {}
  let (vr, vl) := auditRefs env own value.getUsedConstants.toList {} {} {}
  return String.intercalate "\n"
    [s!"BEGIN|{name}|{own}", auditSet env "TYPE" tr, auditSet env "TYPELOCAL" tl,
     auditSet env "PROOF" vr, auditSet env "PROOFLOCAL" vl,
     auditSet env "DIRECT" value.getUsedConstantsAsSet, s!"END|{name}"]

run_cmd do
  let env ← getEnv
  IO.println (auditEndpoint env (Name.mkSimple "RisingFactorial"))
  IO.println (auditEndpoint env (Name.mkSimple "VandermondeIdentity"))
  IO.println (auditEndpoint env (Name.mkSimple "FiniteDimensionalSlTwoRepresentations"))
  IO.println (auditEndpoint env (Name.mkSimple "PolynomialFiniteDifferenceIdentity"))
  IO.println (auditEndpoint env (Name.mkSimple "WeylRootPowerOverlapTransfer"))
  IO.println (auditEndpoint env (Name.mkSimple "InitialLeviHighestLine"))
  IO.println (auditEndpoint env (Name.mkSimple "IrreducibleSuTwoMomentsAndOverlap"))
  IO.println (auditEndpoint env (Name.mkSimple "IrreducibleSuTwoMomentPolynomial"))
  IO.println (auditEndpoint env (Name.mkSimple "RisingFactorialRatioPolynomial"))
  IO.println (auditEndpoint env (Name.mkSimple "SuTwoMomentIdentity"))
  IO.println (auditEndpoint env (Name.mkSimple "AdmissibleBranchParameters"))
  IO.println (auditEndpoint env (Name.mkSimple "MolevNormalizedLowererHighestness"))
  IO.println (auditEndpoint env (Name.mkSimple "MolevCapelliRaiseLowerEvaluation"))
  IO.println (auditEndpoint env (Name.mkSimple "MolevCapelliScalarAction"))
  IO.println (auditEndpoint env (Name.mkSimple "BranchingRaisingCoefficient"))
  IO.println (auditEndpoint env (Name.mkSimple "BranchingSquaredNorm"))
  IO.println (auditEndpoint env (Name.mkSimple "BranchingStepNormRatio"))
  IO.println (auditEndpoint env (Name.mkSimple "RootStringNormMoments"))
  IO.println (auditEndpoint env (Name.mkSimple "BranchingMomentDerivative"))
  IO.println (auditEndpoint env (Name.mkSimple "RootPowerLeviHighestVectors"))
  IO.println (auditEndpoint env (Name.mkSimple "InitialWeylRootPowerOverlap"))
  IO.println (auditEndpoint env (Name.mkSimple "RankFourUnitVectorOverlap"))
  IO.println (auditEndpoint env (Name.mkSimple "RootPowerBranchingNonvanishing"))
  IO.println (auditEndpoint env (Name.mkSimple "AdmissibleBranchingOverlapNonvanishing"))

#print axioms RisingFactorial
#print axioms VandermondeIdentity
#print axioms FiniteDimensionalSlTwoRepresentations
#print axioms PolynomialFiniteDifferenceIdentity
#print axioms WeylRootPowerOverlapTransfer
#print axioms InitialLeviHighestLine
#print axioms IrreducibleSuTwoMomentsAndOverlap
#print axioms IrreducibleSuTwoMomentPolynomial
#print axioms RisingFactorialRatioPolynomial
#print axioms SuTwoMomentIdentity
#print axioms AdmissibleBranchParameters
#print axioms MolevNormalizedLowererHighestness
#print axioms MolevCapelliRaiseLowerEvaluation
#print axioms MolevCapelliScalarAction
#print axioms BranchingRaisingCoefficient
#print axioms BranchingSquaredNorm
#print axioms BranchingStepNormRatio
#print axioms RootStringNormMoments
#print axioms BranchingMomentDerivative
#print axioms RootPowerLeviHighestVectors
#print axioms InitialWeylRootPowerOverlap
#print axioms RankFourUnitVectorOverlap
#print axioms RootPowerBranchingNonvanishing
#print axioms AdmissibleBranchingOverlapNonvanishing
