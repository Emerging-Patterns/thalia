# what the laws of a route behind a need say of it
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../../src/route.bend as R

# what a route does with a request
def run(
  -declared: R.Declaration,
  route: R.Route<declared>,
  asked: R.Asked
) -> IO(R.Said):
  match route:
    case R.Route{_, _, more}:
      R.does(more(Unit{}))(asked)
    case R.Group{_, _}:
      # a group is no one route, and runs nothing
      IO.pure(R.Said, R.Said{404, Value.JNil{}})
    case R.Never{gone, _}:
      match gone:
