# Conway’s edge bound for plane thrackles

## Original statement

Every plane thrackle on $n$ vertices has at most $n$ edges.

## Source or original work

The Open Problems Project credits John Conway with the conjecture in the late nineteen sixties.

## Definitions and assumptions

Draw a finite simple graph with $n$ distinct vertices and $m$ edges in the real plane. Edges are regular smooth simple arcs avoiding vertices in their interiors. Each pair meets exactly once, with distinct tangent lines, including at shared endpoints.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Thrackles

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000030

File SHA-256: d539e9f16a3e7144886dc57e63292962d49ac8dfc55a76e7edc878fcfb80a630

Problem 30, Status, Conway inequality

A \emph{thrackle} is a planar drawing of a graph of $n$ vertices
by edges
which are smooth curves between vertices,
with the condition
that each pair of edges intersect at exactly one point, and have distinct
tangents there.
Another phrasing is that nonincident edges cross exactly once,
and no incident edges share an interior point.
* Origin: Conway, late 1960's.
* Status/Conjectures: Open.
Conway's conjecture is that the number of edges cannot exceed $n$,
