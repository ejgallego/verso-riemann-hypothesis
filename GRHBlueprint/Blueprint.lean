import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import GRHBlueprint.Chapters.LatticeFoundations
import GRHBlueprint.Chapters.TwistedLattice
import GRHBlueprint.Chapters.AdmissibleData
import GRHBlueprint.Chapters.PrimeRemainders
import GRHBlueprint.Chapters.PrimeSums
import GRHBlueprint.Chapters.UpperBound
import GRHBlueprint.Chapters.Spanning
import GRHBlueprint.Chapters.ShortAndEnough
import GRHBlueprint.Chapters.LowerBound
import GRHBlueprint.Chapters.LongForms
import GRHBlueprint.Chapters.MainInequality
import GRHBlueprint.Chapters.OneSidedBound
import GRHBlueprint.Chapters.CriticalLine

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The Generalized Riemann Hypothesis" =>

The upper bound produces short forms with controlled index. A second-moment estimate shows that
few translates of these forms span almost all of the target. The determinant lower bound then
controls the cost of completing the family. Together the three estimates bound a weighted prime
remainder and imply nonvanishing of Dirichlet $`L`-functions to the right of the critical line.
The chapters connect these steps to their Lean declarations in the community formalization.

{include 0 GRHBlueprint.Chapters.LatticeFoundations}
{include 0 GRHBlueprint.Chapters.TwistedLattice}
{include 0 GRHBlueprint.Chapters.AdmissibleData}
{include 0 GRHBlueprint.Chapters.PrimeRemainders}
{include 0 GRHBlueprint.Chapters.PrimeSums}
{include 0 GRHBlueprint.Chapters.UpperBound}
{include 0 GRHBlueprint.Chapters.Spanning}
{include 0 GRHBlueprint.Chapters.ShortAndEnough}
{include 0 GRHBlueprint.Chapters.LowerBound}
{include 0 GRHBlueprint.Chapters.LongForms}
{include 0 GRHBlueprint.Chapters.MainInequality}
{include 0 GRHBlueprint.Chapters.OneSidedBound}
{include 0 GRHBlueprint.Chapters.CriticalLine}

{blueprint_graph}
{blueprint_summary}
