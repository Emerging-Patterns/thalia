
Requests per second on one core of GitHub's runner (AMD EPYC 9V45), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| Axum (Rust) | 117,387 | 45,654 | 11,431 |
| Gin (Go) | 72,885 | 24,506 | 6,160 |
| Express (Node.js) | 50,197 | 35,142 | 13,871 |
| **thalia (Bend)** | **35,824** | **10,507** | **4,010** |
| FastAPI (Python) | 17,210 | 13,059 | 6,588 |

