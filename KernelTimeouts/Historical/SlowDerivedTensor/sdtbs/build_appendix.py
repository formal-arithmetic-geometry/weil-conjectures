from __future__ import annotations

import gzip
import re
from pathlib import Path

root = Path(".")
data = root / "data"
rows = []


def raw_file(stem: str) -> str:
    for suffix in (".raw.gz", ".raw"):
        name = stem + suffix
        if (data / name).exists():
            return name
    raise FileNotFoundError(stem)


def clean(text: str, limit: int = 105) -> str:
    text = " ".join(text.split()).replace("|", "\\|")
    return text[:limit] + ("..." if len(text) > limit else "")


def add_raw(group: str, role: str, left: str, right: str | None,
            pretty_left: str, pretty_right: str = "-") -> None:
    l = raw_file(left)
    r = raw_file(right) if right else ""
    rows.append((group, "raw", "checked / stored" if group != "STM33" else "left / right",
                 role, clean(pretty_left), clean(pretty_right), l, r,
                 "Direct raw inspection" if group != "STM33" else "Independent replay"))


add_raw("Direct", "outer proposition Type", "direct-checked-type", "direct-stored-type",
        "IsLeftDerivedFunctor₂(curriedTensor D, μNatTrans Qh, W, W)",
        "IsLeftDerivedFunctor₂(curriedTensor D, μNatTrans Qh, W, W)")
add_raw("Direct", "target curriedTensor D", "source-tensor-0-checked", "source-tensor-0-stored",
        "curriedTensor D [MC-D, checked levels]",
        "curriedTensor D [MC-D, stored levels]")
add_raw("Direct", "source curriedTensor K", "source-tensor-1-checked", "source-tensor-1-stored",
        "curriedTensor K [shortcut, DerivedCategory colimits support]",
        "curriedTensor K [shortcut, Sheaf colimits support]")
add_raw("Direct", "K instance, all 8 arguments", "k-checked", "k-stored",
        "MC-K-shortcut/8 [arg3 = DerivedCategory.instHasColimitsOfSize_weilConjectures]",
        "MC-K-shortcut/8 [arg3 = CategoryTheory.Sheaf.instHasColimitsOfSize]")
add_raw("Direct", "μNatTrans Qh", "mu-0-checked", "mu-0-stored",
        "μNatTrans Qh [K shortcut, MC-D]", "μNatTrans Qh [K shortcut, MC-D]")
for i in (0, 1):
    add_raw("Direct", f"MC-D occurrence {i}", f"mc-d-{i}-checked", f"mc-d-{i}-stored",
            "MC-D/10 [checked levels]", "MC-D/10 [stored levels]")

add_raw("Wrapped", "outer proposition Type", "wrapped-checked-type", "wrapped-stored-type",
        "IsLeftDerivedFunctor₂(curriedTensor D, μNatTrans Qh, W, W)",
        "IsLeftDerivedFunctor₂(derivedTensor, μNatTrans Qh, W, W)")
add_raw("Wrapped", "target tensor versus wrapper", "wrapped-source-tensor-0-checked",
        "wrapped-target-wrapper-0-stored", "curriedTensor D [MC-D]",
        "AlgebraicGeometry.Etale.derivedTensor")
add_raw("Wrapped", "source curriedTensor K", "wrapped-source-tensor-1-checked",
        "wrapped-source-tensor-0-stored",
        "curriedTensor K [shortcut, DerivedCategory colimits support]",
        "curriedTensor K [shortcut, Sheaf colimits support]")
add_raw("Wrapped", "K instance, all 8 arguments", "wrapped-k-checked", "wrapped-k-stored",
        "MC-K-shortcut/8 [arg3 = DerivedCategory colimits support]",
        "MC-K-shortcut/8 [arg3 = Sheaf colimits support]")
add_raw("Wrapped", "μNatTrans Qh", "wrapped-mu-0-checked", "wrapped-mu-0-stored",
        "μNatTrans Qh [K shortcut, MC-D]", "μNatTrans Qh [K shortcut, MC-D]")
add_raw("Wrapped", "MC-D in μ", "wrapped-mc-d-1-checked", "wrapped-mc-d-0-stored",
        "MC-D/10 [checked μ argument]", "MC-D/10 [stored μ argument]")
add_raw("Wrapped", "MC-D in inferred target tensor", "wrapped-mc-d-0-checked", None,
        "MC-D/10 [checked target tensor]", "- (stored derivedTensor hides this argument)")

stm_roles = [
    ("outer equality Type", "checked-type", "stored-type"),
    ("tensorObj provider", "provider", "provider"),
    ("provider WHNF", "provider-whnf", "provider-whnf"),
    ("tensorObj field", "field", "field"),
    ("field WHNF", "field-whnf", "field-whnf"),
    ("inferred proof Type", "proof-type", "proof-type"),
    ("source Functor.comp", "source", "source"),
    ("source curriedTensor K", "tensor", "tensor"),
    ("K instance", "k", "k"),
    ("transport Functor.obj", "transport", "transport"),
    ("toDerivedMonoidal wrapper", "q", "q"),
    ("wrapper inferred Type", "q-type", "q-type"),
    ("wrapper delta and beta result", "q-beta", "q-beta"),
    ("wrapper full WHNF", "q-whnf", "q-whnf"),
    ("uncurried source functor", "uncurry", "uncurry"),
]
stm_heads = {}
for line in (data / "stm33.out").read_text().splitlines():
    match = re.match(r"\[CAPTURE\] (stm-[^ ]+) head=(.*) hash=", line)
    if match:
        stm_heads[match.group(1)] = match.group(2)
for role, left_stem, right_stem in stm_roles:
    if left_stem == "checked-type":
        add_raw("STM33", role, "stm-checked-type", "stm-stored-type",
                "tensorObj equality, checked Type", "tensorObj equality, stored Type")
    else:
        add_raw("STM33", role, f"stm-{left_stem}-left", f"stm-{right_stem}-right",
                stm_heads[f"stm-{left_stem}-left"],
                stm_heads[f"stm-{right_stem}-right"])


def event_role(group: str, call: int) -> str:
    direct = {
        2: "derivedness proposition",
        38: "target Functor.obj",
        39: "target Functor.mk",
        47: "target Functor.obj",
        48: "target tensorObj",
        49: "target _aux_1",
        52: "class provider",
        1245: "source Functor.obj",
        1246: "source Functor.mk",
    }
    wrapped = {
        48: "target tensorObj", 49: "target _aux_1",
        52: "different target providers", 53: "provider class Type",
        74: "K shortcut class arguments", 1345: "shortcut proof projection",
    }
    return (direct if group == "D540" else wrapped).get(call, "comparison")


def pair_excerpt(left: str, right: str) -> tuple[str, str]:
    left = left.removeprefix("LEFT ").strip()
    right = right.removeprefix("RIGHT ").strip()
    pos = 0
    while pos < min(len(left), len(right)) and left[pos] == right[pos]:
        pos += 1
    start = max(0, pos - 28)
    if pos < 65:
        start = 0
    return clean(left[start:start + 105]), clean(right[start:start + 105])


for group, source in (("D540", data / "direct-selected-full.txt.gz"),
                      ("W514", data / "wrapped-root-full-events.txt")):
    opener = gzip.open if source.suffix == ".gz" else open
    with opener(source, "rt") as handle:
        triple = []
        seen = {}
        for line in handle:
            triple.append(line)
            if len(triple) != 3:
                continue
            header, left, right = triple
            triple = []
            match = re.fullmatch(r"FULL (\S+) root=(\d+) call=(\d+) parent=(\d+) depth=(\d+)\n",
                                 header)
            if not match or not left.startswith("LEFT ") or not right.startswith("RIGHT "):
                raise ValueError(f"malformed event: {header[:100]}")
            kind, root_id, call_id, parent_id, depth = match.groups()
            key = (call_id, kind)
            ordinal = seen.get(key, 0)
            seen[key] = ordinal + 1
            filename = f"pair-{group}-c{call_id}-{kind}-{ordinal}.txt.gz"
            with gzip.open(data / filename, "wt", compresslevel=9) as target:
                target.write(header + left + right)
            l, r = pair_excerpt(left, right)
            rows.append((f"{group} c{call_id} p{parent_id} d{depth}", kind,
                         "checked / stored", event_role(group, int(call_id)),
                         l, r, filename, filename, "Actual Kernel event"))
        if triple:
            raise ValueError(f"incomplete event in {source}")


def link(name: str, prefix: str) -> str:
    return f"[raw]({prefix}{name})" if name else "-"


def render(prefix: str) -> str:
    out = [
        "## Compared Expression Appendix",
        "",
        f"[Capture inventory] {len(rows)} rows. L is checked/inferred or STM left; "
        "R is stored/expected or STM right. Event stages are separate checkpoints. "
        "Excerpts start near the first textual difference and are truncated; linked captures are lossless.",
        "",
        "| Run/root and call | Stage | Side | Semantic role | Pretty-printed pair, abbreviated | Lossless raw capture |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for group, stage, side, role, l, r, lf, rf, evidence in rows:
        links = link(lf, prefix)
        if rf and rf != lf:
            links += " L; " + link(rf, prefix) + " R"
        out.append(f"| {group} | {stage} | {side} | {role} [{evidence}] | "
                   f"L: `{l}`<br>R: `{r}` | {links} |")
    return "\n".join(out) + "\n"


(root / "COMPARED-PAIRS.md").write_text(render("data/"))
(root / "APPENDIX-FOR-REPORTS.md").write_text(render("sdtbs/data/"))
(root / "COMPARED-PAIRS.tsv").write_text(
    "run_root_call\tstage\tside\trole\tleft_excerpt\tright_excerpt\tleft_raw\tright_raw\tevidence\n"
    + "".join("\t".join(row) + "\n" for row in rows)
)
for report in (
    "ROUND33-K-DIVERGENCE.md",
    "ROUND33-D-DERIVEDMONOIDAL-DIVERGENCE.md",
    "ROUND33-CAUSAL-CHAIN.md",
):
    path = root / report
    if not path.exists():
        continue
    body = path.read_text().split("## Compared Expression Appendix", 1)[0].rstrip()
    path.write_text(body + "\n\n" + render("sdtbs/data/"))
print(f"compared pairs: {len(rows)}")
