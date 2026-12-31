# what the laws of a route behind a need say of it
import Base
import ../../src/route.bend as R

# what a route does with a request
def run(
  -declared: R.Declaration,
  route: R.Route<declared>,
  asked: R.Asked
) -> IO(R.Said):
  match route:
    case R.Route{_, run}:
      run(asked)
    case R.Never{gone, _}:
      match gone:
