import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import GRHBlueprint.Chapters.TwistedLattice
import GRHBlueprint.Chapters.AdmissibleData
import GRHBlueprint.Chapters.ShortAndEnough
import GRHBlueprint.Chapters.LongForms
import GRHBlueprint.Chapters.MainInequality
import GRHBlueprint.Chapters.OneSidedBound
import GRHBlueprint.Chapters.CriticalLine

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The Generalized Riemann Hypothesis" =>

This Blueprint follows the top-level spine of the Lean proof of the Generalized Riemann Hypothesis
for Dirichlet $`L`-functions, from twisted lattices and the admissible data to the public
statements. Every node is attached to a declaration of the community-maintained
`leanprover-community/riemann-hypothesis` formalization.

{include 0 GRHBlueprint.Chapters.TwistedLattice}
{include 0 GRHBlueprint.Chapters.AdmissibleData}
{include 0 GRHBlueprint.Chapters.ShortAndEnough}
{include 0 GRHBlueprint.Chapters.LongForms}
{include 0 GRHBlueprint.Chapters.MainInequality}
{include 0 GRHBlueprint.Chapters.OneSidedBound}
{include 0 GRHBlueprint.Chapters.CriticalLine}

{blueprint_graph}
{blueprint_summary}
