"""Hold each file against the OpenAPI 3.1 schema, as strict JSON first."""
import json
import sys

from openapi_spec_validator import OpenAPIV31SpecValidator

for name in sys.argv[1:]:
    with open(name, encoding="utf-8") as file:
        try:
            OpenAPIV31SpecValidator(json.load(file)).validate()
        except Exception as error:
            sys.exit(f"{name}: {error}")
