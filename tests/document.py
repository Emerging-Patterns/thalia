"""Hold each file against the OpenAPI 3.1 schema, as strict JSON first: no
object in one may have a name twice."""
import json
import sys

from openapi_spec_validator import OpenAPIV31SpecValidator

def once(pairs):
    """An object's members, of which `json` alone would keep the last of a name."""
    names = [name for name, _ in pairs]
    twice = sorted({name for name in names if names.count(name) > 1})
    if twice:
        raise ValueError(f"an object has {twice} twice")
    return dict(pairs)


for name in sys.argv[1:]:
    with open(name, encoding="utf-8") as file:
        try:
            OpenAPIV31SpecValidator(
                json.load(file, object_pairs_hook=once)
            ).validate()
        except Exception as error:
            sys.exit(f"{name}: {error}")
