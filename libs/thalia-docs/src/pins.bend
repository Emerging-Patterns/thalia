# The files the two pages load, each at one version, and the hash a browser
# holds each to. To move a version on: docs/reference.md, "Moving a version on".
# tests/smoke.sh asks a server for the pages and expects what is here.
#
# Trusted, not proved: that each hash is that of the file at that version, which
# only a browser finds out; a wrong one leaves the page blank.
import Base

# the folder Scalar's script is loaded from: @scalar/api-reference 1.89.0 (MIT)
def pins.scalar() -> String:
  "https://cdn.jsdelivr.net/npm/@scalar/api-reference@1.89.0/dist/browser/"

# the hash of its standalone.js
def pins.scalar.script() -> String:
  "sha384-xe2T/vWpnA8/GyHv6E94/qAF/Ajwj9UzVI2Q5fRon0voFzu5RRIIc+3+XDsFp5zB"

# the folder Swagger UI's script and style are loaded from: swagger-ui-dist
# 5.36.0 (Apache-2.0)
def pins.swagger() -> String:
  "https://cdn.jsdelivr.net/npm/swagger-ui-dist@5.36.0/"

# the hash of its swagger-ui-bundle.js
def pins.swagger.script() -> String:
  "sha384-fUpRgC19yPykTqzdrUbdAg8NTiu16NEKf9U12J+IJWCg8/1mEI8f2+PEIz60Wyd+"

# the hash of its swagger-ui.css
def pins.swagger.style() -> String:
  "sha384-z/AtSaOHGn5MJ5auAHXUypohywlIWLBZo1jeGmhdpVIbCnFhxAH92cwdV41oyINc"
