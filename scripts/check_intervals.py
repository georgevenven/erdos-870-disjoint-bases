"""Exact arithmetic for the finite template in Sections 4–6.

Read the displayed input rows and sum tables from the manuscript. The small
interval bounds checked here are necessary tests, separate from the Lean proof.
The test checks fixed inequalities, the symbolic cut margins and the printed
powers. It does not prove the uniform error estimates, the low-range argument
or the iteration. Those checks are in Lean. Only the standard library is used.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise ValueError(message)


def sums(rows, code):
    return tuple(sum(rows[i][j] for i in code) for j in (0, 1))


def merge(intervals):
    """Merge only overlapping real intervals, since endpoints scale by U."""
    out = []
    for u, v in sorted(intervals):
        require(u <= v, "inverted interval")
        if out and u <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], v))
        else:
            out.append((u, v))
    return out


def between(text, start, stop):
    require(text.count(start) == 1, f"expected one occurrence of {start}")
    tail = text.split(start)[1]
    require(stop in tail, f"missing delimiter {stop}")
    return tail.split(stop, 1)[0]


def read_rows(tex):
    scales = between(tex, r"\text{parameter}", r"\end{array}")
    labels, powers = scales.split(r"\text{exponent of } b")
    keys = re.findall(r"&([A-Z])", labels)
    values = list(map(int, re.findall(r"&(\d+)", powers)))
    require(keys == list("PWZKQMLHJU") and values == [4,7,10,12,14,16,18,22,25,50],
            "power table disagrees with the stage parameters")
    powers = dict(zip(keys, values))
    require(powers["H"]+powers["M"] < powers["U"], "pad spacing must be smaller than U")
    # Read each endpoint including its cut, in the specified row order.
    rows = between(tex, r"\label{eq:rows}", r"\end{array}")
    fields = re.findall(r"(\d+)\s*&\s*\[([^\],]+),([^\]]+)\]", rows)
    require([i for i, _, _ in fields] == list("0123"), "wrong row indices")
    raw = {}
    cuts = {}
    for i, low, high in fields:
        endpoints = []
        for side, field in enumerate((low, high)):
            parts = re.fullmatch(r"(0|[1-9]\d*U)([+-]\\D(?:plus|minus))?", field.strip())
            require(parts, f"unrecognized endpoint {field}")
            endpoints.append(int(parts.group(1).rstrip("U")))
            if parts.group(2):
                cuts[i, side] = parts.group(2)
        raw[i] = tuple(endpoints)
    require(list(raw.values()) == [(0,128),(256,320),(704,768),(968,1024)], "raw ranges")
    require(cuts == {("0",1):r"-\Dplus", ("1",0):r"+\Dminus", ("3",1):r"-\Dplus"},
            "wrong location or sign for an endpoint cut")
    centers = between(tex, r"\head{The remaining ranges}", r"\]")
    require("Rows $0,1,2,3$" in centers, "wrong order of rows in the center table")
    inner = dict(zip("0123", read_intervals(centers, 4)))
    require(list(inner.values()) == [(8,127),(257,319),(705,767),(969,1023)],
            "unexpected center bounds")
    for i, (l, r) in inner.items():
        require(raw[i][0] < l < r < raw[i][1], f"insufficient margins in row {i}")
    return raw, cuts, inner


def read_intervals(text, count):
    intervals = [(int(l), int(r)) for l,r in re.findall(r"\[(\d+),(\d+)\]", text)]
    require(len(intervals) == count, f"expected {count} printed intervals")
    return intervals


def coverage(tex, inner):
    triples = re.findall(r"(\d{3})\s*&\[(\d+),(\d+)\]", tex)
    require([c for c,_,_ in triples] == "000 001 011 002 003 013 022 122".split(),
            "unexpected coverage triples or ordering")
    tri = []
    for code, lo, hi in triples:
        interval = sums(inner, code)
        require(interval == (int(lo), int(hi)), f"wrong triple {code}")
        tri.append(interval)
    require(merge(tri[:7]) == [(24,1661)] and tri[7] == (1667,1853),
            "three-term coverage")
    quad = [(l+x, r+y) for l,r in merge(tri) for x,y in (inner['0'],inner['3'])]
    require(merge(quad) == [(32,2876)], "four-term starting range")
    extra = between(tex, "The sums $", "Thus four terms cover")
    codes, ends = extra.split("respectively")
    codes = re.findall(r"\d{4}", codes)
    require(codes == ["0233","0333","1333","2233"], "four-term codes or ordering")
    for code, printed in zip(codes, read_intervals(ends, 4)):
        interval = sums(inner, code)
        require(interval == printed, f"wrong quadruple {code}")
        quad.append(interval)
    require(merge(quad) == [(32,3580)], "four-term coverage")
    require(32 + 3328 + 1 < 3580 and 4*1216 < 3328 + 1664 and 1216 < 3328 and 1664 < 3328,
            "padding inequalities")
    print("Coverage ranges", merge(tri), merge(quad))


def cut_margins(tex):
    # The permitted deviation below 1664U is W+r(HM+w). Above it the
    # deviation is W+r(LM+w). The touching triples must miss by 2W.
    definitions = re.search(
        r"\\Dplus=r\(HM\+w\)\+(\d+)W,\\qquad\s+\\Dminus=r\(LM\+w\)\+(\d+)W\s*\.", tex)
    require(definitions is not None, "missing cut definitions")
    fit = between(tex, r"\label{eq:fit}", r"\end{equation}").strip()
    signs = re.fullmatch(r"\[(\d+)U\+(\d+)W-\\Dplus,\\\s+(\d+)U-(\d+)W\+\\Dminus\],",fit)
    require(signs is not None, "fit bounds have the wrong signs or cuts")
    lower, left, upper, right = map(int, signs.groups())
    plus, minus = map(int, definitions.groups())
    require((lower,upper) == (1664,1664), "wrong center of fit interval")
    require(plus - left == minus - right == 1, "fit interval must allow one W")
    require(left == right == 2, "touching triples must miss by two W")
    # The coefficient r records total pad displacement, with h=r+3.
    for expression in (r"r(d+HM)+1664U-\Dplus-3w=Y-3W-hw\ge Y-4W",
                       r"r(d-LM)+1664U+\Dminus+3w=Y+3W+hw\le Y+4W",
                       r"d=3328U,\qquad Y=rd+1664U",
                       r"4\cdot1216<3328+1664", r"$1216<3328$",
                       r"2\cdot496+1168=2160"):
        require(tex.count(expression) == 1, f"printed arithmetic changed at {expression}")
    require(2*496+1168 == 2160 > 1664, "two left terms and a right term")
    print("Both cuts leave the required gap of 2W.")


def exclusion(tex, raw, cuts):
    raw3 = {''.join(c):sums(raw,c) for c in combinations_with_replacement(raw,3)}
    below = [code for code,(_,u) in raw3.items() if u <= 1664]
    printed = between(tex, "upper endpoint at most $1664$ are", r"\]")
    require(re.findall(r"\d{3}", printed) == below, "wrong list of upper endpoints")
    touch = {k:v for k,v in raw3.items() if v[0] <= 1664 <= v[1]}
    require(touch == {"022":(1408,1664), "113":(1480,1664), "122":(1664,1856)},
            "unexpected endpoint triple")
    require(min(l for l,_ in raw3.values() if l > 1664) == 1672, "next lower endpoint")
    print("Uncut endpoint triples", touch)
    # The fit window is strictly inside [1664-cut_plus, 1664+cut_minus].
    # The three touching triples must lose the appropriate endpoint.
    for code,(l,u) in touch.items():
        side = int(u == 1664)
        actual = [cuts[i,side] for i in code if (i,side) in cuts]
        require(actual == ([r"-\Dplus"] if side else [r"+\Dminus"]), f"bad cut for {code}")
    pair_sums = merge(sums(raw,c) for c in combinations_with_replacement(raw,2))
    gaps = [(a[1], b[0]) for a,b in zip(pair_sums, pair_sums[1:])]
    require((1152,1224) in gaps and (448,512) in gaps, "pair-sum gaps")
    require(1152 < 1664-496 < 1224 and 448 < 1664-1168 < 512 and
            320 < 1664-2*496 < 704 and 496+1168 == 1664, "left and right roles")
    # For every other pattern overestimate both deviations by 1 and
    # the distance of a fit from 1664 by 1/10, in units of U.
    margin = Fraction(1,10)
    all_rows = dict(raw, L=(495,497), R=(1167,1169))
    legal = []
    codes = list(combinations_with_replacement(all_rows,3))
    for code in codes:
        key = ''.join(code)
        lo, hi = sums(all_rows,code)
        if key not in touch and lo <= 1664+margin and hi >= 1664-margin:
            legal.append(key)
    require(legal == ["0LR"], "unintended representation type")
    print(f"Classified {len(codes)} unordered triple types with repetition. Survivor", legal)


def check(tex):
    raw, cuts, inner = read_rows(tex)
    coverage(tex, inner)
    cut_margins(tex)
    exclusion(tex, raw, cuts)


if __name__ == "__main__":
    source = Path(__file__).with_name("disjoint-bases.tex").read_bytes()
    print("LaTeX SHA-256", sha256(source).hexdigest())
    check(source.decode("utf-8"))
    print("PASS. These checks only concern the finite interval template.")
