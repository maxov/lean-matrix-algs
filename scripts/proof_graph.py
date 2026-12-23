"""Convert scripts/Catalog.lean --references output to a directed GraphML proof map."""
from collections import defaultdict
from xml.sax.saxutils import escape
import sys


def read_catalog(lines):
    declarations = {}
    edges = defaultdict(set)
    for line in lines:
        fields = line.rstrip("\n").split("\t")
        if fields[0] == "D":
            _, module, name, kind, _ = fields
            # A generated equation can occur in multiple compiled modules.
            declarations.setdefault(name, (module, kind))
        elif fields[0] == "R":
            _, name, prerequisite, part = fields
            edges[prerequisite, name].add(part)
    if not declarations or not edges:
        raise ValueError("Expected a complete catalog with --references")
    return declarations, edges


def graphml(declarations, edges):
    ids = {name: f"n{i}" for i, name in enumerate(sorted(declarations))}
    yield '<?xml version="1.0" encoding="UTF-8"?>'
    yield '<graphml xmlns="http://graphml.graphdrawing.org/xmlns">'
    for key, target in (("name", "node"), ("module", "node"), ("kind", "node"), ("part", "edge")):
        yield f'<key id="{key}" for="{target}" attr.name="{key}" attr.type="string"/>'
    yield '<graph edgedefault="directed">'
    for name, node in ids.items():
        module, kind = declarations[name]
        yield (f'<node id="{node}"><data key="name">{escape(name)}</data>'
               f'<data key="module">{escape(module)}</data><data key="kind">{kind}</data></node>')
    for source, target in sorted(edges):
        parts = ",".join(sorted(edges[source, target]))
        yield (f'<edge source="{ids[source]}" target="{ids[target]}">'
               f'<data key="part">{parts}</data></edge>')
    yield '</graph></graphml>'


if __name__ == "__main__":
    catalog = read_catalog(sys.stdin)
    if "--check-clients" in sys.argv:
        from check_clients import check_clients
        used, tested = check_clients(*catalog)
        print(f"{used} Computation modules reach production proofs. "
              f"{len(tested)} more have named test or example clients.", file=sys.stderr)
    for line in graphml(*catalog):
        print(line)
