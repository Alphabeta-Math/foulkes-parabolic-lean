#!/usr/bin/env python3
"""Assemble one manuscript from the preserved source notes, without changing mathematics."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / 'english/source-notes'
OUTPUT = ROOT / 'english/foulkes-partial-results.tex'
BASE_REVISION = '8c2506a670c2ed0d2dbfd2718571ab89700bc887'

PARTS = [
    ('three-row-two', 'Positive counts for three-row Foulkes constituents', r'\section{Precise scope', 'Native Lean package: 29 registered items; exact endpoint reviews and final audits are recorded in the repository.'),
    ('general-branching-overlap', 'Root-string moments and branching nonvanishing', 'All indices', 'Native Lean package: 24 registered items. Displayed equation numbers (1)--(6) are local to this chapter.'),
    ('formalization-support', 'Supporting lemmas for the formalizations', r'\section{English statements', 'Substantial standalone support statements have two independent endpoint reviews. The notation and coordinate convention are specified in each section.'),
    ('gl3-branching-overlap', 'A harmonic-projection calculation in rank three', r'Let $V=', 'This earlier, independently reviewed English calculation is retained with its explicit Fischer-form normalization. Its harmonic-projection construction has no separate completed Lean formalization.'),
    ('transversal-restriction', 'An auxiliary transversal Mackey component', r'\section{Setting', 'This is an auxiliary English derivation for the source\'s Question~15. Prior-art comparison and a separate Lean formalization remain unfinished. Smaller plethysms and Kronecker multiplicities remain in its conclusion.'),
]

PREAMBLE = r'''\documentclass[11pt,notitlepage]{report}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{fontspec,unicode-math}
\setmainfont{Nimbus Roman}
\setmonofont{DejaVu Sans Mono}
\usepackage{fvextra,seqsplit,newunicodechar}
\DefineVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}
\newunicodechar{ℓ}{\ensuremath{\ell}}
\newunicodechar{⋯}{\ensuremath{\cdots}}
\newunicodechar{₁}{\ensuremath{_1}}
\newunicodechar{₂}{\ensuremath{_2}}
\let\supporttexttt\texttt
\renewcommand{\texttt}[1]{\supporttexttt{\seqsplit{#1}}}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage[unicode,hidelinks]{hyperref}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{}
\urlstyle{same}
\setlength{\emergencystretch}{3em}
\newcommand{\C}{\mathbb C}
\newcommand{\qb}[2]{\begin{bmatrix}#1\\#2\end{bmatrix}_q}
\newcommand{\qi}[1]{[#1]_q}
\newcommand{\rise}[2]{(#1)^{\overline{#2}}}
\newcommand{\fall}[2]{(#1)_{\underline{#2}}}
\newcommand{\Ind}{\operatorname{Ind}}
\newcommand{\Res}{\operatorname{Res}}
\newcommand{\Inf}{\operatorname{Inf}}
\newcommand{\Sym}{\operatorname{Sym}}
\newtheorem{theorem}{Theorem}[chapter]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\title{Foulkes Modules: Positive Counts and Parabolic Branching\\[0.6em]
\large Partial results and supporting calculations}
\author{Ian Xiao}
\date{30 November 2026}
\hypersetup{pdfauthor={Ian Xiao},pdftitle={Foulkes Modules: Positive Counts and Parabolic Branching}}
\begin{document}
\maketitle
\begin{abstract}
The uniform positive Specht-decomposition problem for Foulkes modules,
listed by Heged\"us and Madireddi in \emph{Some Properties of the
Generalized Foulkes Module}~\cite{HM}, remains open. For shapes
$(ab-r-2,r,2)$, with $a,b\ge4$, $r\ge2$ and $2r+2\le ab$, we give a
Gaussian-product formula and a positive marked-tree count; blocks of size
four admit an elementary integer-pair rule. We also evaluate a nonzero
root-power pairing between the highest lines for the Levis omitting the
first and second axes in arbitrary-rank polynomial $\mathrm{GL}_m$
representations. Xiao's string-diagrammatic generalized Mackey and
parabolic-intersection machinery~\cite{Xiao} identifies the Foulkes weight
orbits and underlies an auxiliary transversal restriction calculation.
Classical KOH, branching and Capelli inputs are attributed separately.
The article includes the supporting formalization lemmas and an earlier
rank-three harmonic-projection proof. The two main partial results have
Lean formalizations; the auxiliary calculations retain their stated
research status.
\end{abstract}

\section*{AI usage disclaimer}
All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in \emph{Bimodule String Diagrams and the Generalized Mackey Decomposition}~\cite{Xiao}.

\noindent\(\checkmark\) \textbf{Lean verified} for the two main partial results. Auxiliary English-only calculations retain their stated scope.\par

\paragraph{Scope and reading guide.}
Chapters~\ref{chapter:three-row-two} and
\ref{chapter:general-branching-overlap} contain the two main formalized
partial results. Chapter~\ref{chapter:formalization-support} records
substantial supporting lemmas and their English proofs.
Chapter~\ref{chapter:gl3-branching-overlap} preserves a rank-three
calculation in its original normalization.
Chapter~\ref{chapter:transversal-restriction} treats only the transversal
component of the source's restriction question; its formula retains
smaller plethysms and Kronecker coefficients. Neither the combined
manuscript nor these auxiliary calculations solve the full uniform
Foulkes problem. Variables are local to their chapters, and any switch
between zero-based and one-based indices is stated explicitly.

\tableofcontents
'''


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def namespace_labels(text, prefix, undo=False):
    pattern = r'\\(label|ref|eqref|pageref|autoref)\{([^{}]+)\}'
    def replace(match):
        name = match[2]
        if undo:
            if not name.startswith(prefix + ':'):
                raise ValueError(f'Missing label namespace: {name}')
            name = name[len(prefix) + 1:]
        else:
            name = prefix + ':' + name
        return '\\' + match[1] + '{' + name + '}'
    return re.sub(pattern, replace, text)


def main():
    output = [PREAMBLE]
    entries = {}
    bindings = []
    for name, title, start, status in PARTS:
        source = (NOTES / (name + '.tex')).read_text()
        bibliography = re.search(r'\\begin\{thebibliography\}\{[^}]*\}(.*?)\\end\{thebibliography\}', source, re.S)
        if bibliography:
            for match in re.finditer(r'\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem|\Z)', bibliography[1], re.S):
                # Keep the first full citation for shared keys; original variants remain archived.
                entries.setdefault(match[1], match[2].strip())
        body = source[source.index(start):]
        if bibliography:
            body = body[:body.index(r'\begin{thebibliography}')]
        else:
            body = body[:body.index(r'\end{document}')]
        # Replace repeated verification boilerplate with the common status/verification section.
        if r'\paragraph{Formal verification.}' in body:
            body = body[:body.index(r'\paragraph{Formal verification.}')]
        body = body.rstrip() + '\n'
        transformed = namespace_labels(body, name)
        assert namespace_labels(transformed, name, undo=True) == body
        output += ['\n\\chapter{' + title + '}\\label{chapter:' + name + '}\n',
                   '\\paragraph{Status and conventions.} ' + status + '\n\n',
                   '% BEGIN PRESERVED BODY: ' + name + '\n', transformed,
                   '% END PRESERVED BODY: ' + name + '\n']
        bindings.append({'source':str((NOTES/(name+'.tex')).relative_to(ROOT)),
                         'sourceSha256':digest(source), 'chapter':name,
                         'preservedBodySha256':digest(body), 'generatedBodySha256':digest(transformed),
                         'verifiedReversibleTransformation':'Prefix local LaTeX label/reference identifiers only; the full preserved body is otherwise byte-identical.'})
    # Prefer the exact branching-source citation to the older GL3 citation (same key).
    assert {'HM','Xiao','DIP','PPS','Molev','Brennan'} == set(entries)
    output += [r'''
\chapter*{Formal verification and source records}
\addcontentsline{toc}{chapter}{Formal verification and source records}
The two completed Lean packages contain 29 and 24 registered items.
Their dependency graphs, exact English--Lean endpoint reviews, final
compiler receipts and standard-axiom audits are retained in the
\href{https://github.com/Alphabeta-Math/foulkes-parabolic-lean}{repository}.
The exact code closeout is
\href{https://github.com/Alphabeta-Math/foulkes-parabolic-lean/tree/0b982c202da246140b59bfe8bd0a9ecc5f953724}{revision 0b982c2}.
Both packages use Lean~4.36.0-rc2, Mathlib revision
\texttt{048fffa1dbcd080d3058fab41d8c188168595c22}, and TauCeti revision
\texttt{b2350004c40546f72a9ed4f47921b94b9517174e}.
Selected local quantum-minor adaptations preserve the provenance of
TauCeti revision \texttt{4015761eda3b1a2376b3fc5193ff0e3f5e4c707f}.
The final audits allow only Lean's standard \texttt{propext},
\texttt{Classical.choice} and \texttt{Quot.sound} axioms.
Two independent endpoint reviewers checked each important translated
statement. The GL3 harmonic construction and the auxiliary transversal
formula do not receive additional Lean proof credit by their inclusion here.

This single manuscript consolidates five earlier documents.
The repository preserves their source notes and the exact reviewed
historical versions. Consolidation changes presentation, shared metadata,
reference identifiers and bibliography placement; it does not change the
mathematical statements or proofs in those source bodies. The consolidation
receipt records the source hashes and reversible body comparisons.
Consulted-literature corrections, dismissed concerns and reading limits
are retained in the repository's full literature ledger and final report.

\begin{thebibliography}{9}
''']
    for key, value in entries.items():
        output += ['\\bibitem{' + key + '} ' + value + '\n']
    output += ['\\end{thebibliography}\n\\end{document}\n']
    text = ''.join(output)
    labels = re.findall(r'\\label\{([^}]+)\}',text)
    refs = re.findall(r'\\(?:ref|eqref|pageref|autoref)\{([^}]+)\}',text)
    assert len(labels) == len(set(labels)), 'Duplicate labels'
    assert set(refs) <= set(labels), set(refs)-set(labels)
    assert len(re.findall(r'\\begin\{abstract\}',text))==1
    assert len(re.findall(r'\\begin\{thebibliography\}',text))==1
    OUTPUT.write_text(text)
    receipt={'sourceRevisionBeforeConsolidation':BASE_REVISION,
             'scope':'All five former English PDFs; mathematical bodies preserved, local labels namespaced; unified title/abstract/disclosure/contents/bibliography.',
             'mathematicalProofsChanged':False,'leanFilesChanged':False,
             'sources':bindings,'texSha256':digest(text),
             'bibliographyKeys':list(entries),'labelsUnique':True,'allReferencesResolveStructurally':True}
    (ROOT/'english/consolidation-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(f'Combined {len(PARTS)} source documents into {OUTPUT.relative_to(ROOT)}')

if __name__=='__main__':
    main()
