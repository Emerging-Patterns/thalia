# Changelog

## [0.15.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.14.0...thalia-docs-v0.15.0) (2027-01-02)


### Bug Fixes

* how to import each package from the Bend hub, and a whole sentence that says what each one is ([#161](https://github.com/Emerging-Patterns/thalia/issues/161)) ([21e9299](https://github.com/Emerging-Patterns/thalia/commit/21e92998dbba47d3533a0b94e31b3d48954b9e57))

## [0.14.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.13.0...thalia-docs-v0.14.0) (2026-12-31)


### Bug Fixes

* the docs on plugin order, a second stop signal and cookie inputs ([#149](https://github.com/Emerging-Patterns/thalia/issues/149)) ([bd1b7a5](https://github.com/Emerging-Patterns/thalia/commit/bd1b7a592265b14dcc62746488a19ebabe47075d))


### Performance Improvements

* on ezhttp 0.62, which spends less on each reply ([#153](https://github.com/Emerging-Patterns/thalia/issues/153)) ([2ea937b](https://github.com/Emerging-Patterns/thalia/commit/2ea937b1f286c24af0dcfbf5570503b0530b1759))

## [0.13.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.12.0...thalia-docs-v0.13.0) (2026-12-31)


### Features

* thalia-docs keeps the OpenAPI document, made once ([#138](https://github.com/Emerging-Patterns/thalia/issues/138)) ([52b71d1](https://github.com/Emerging-Patterns/thalia/commit/52b71d1ea22cb4ce212e496cda3af72caa31f879))


### Performance Improvements

* on ezhttp 0.61, which reads a request's headers in one pass ([#139](https://github.com/Emerging-Patterns/thalia/issues/139)) ([8a3dd9a](https://github.com/Emerging-Patterns/thalia/commit/8a3dd9a2275a6977868232f8607c78dc98b45721))

## [0.12.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.11.0...thalia-docs-v0.12.0) (2026-12-31)


### ⚠ BREAKING CHANGES

* thalia-docs serves Scalar or Swagger UI instead of a page of its own ([#126](https://github.com/Emerging-Patterns/thalia/issues/126))

### Features

* thalia-docs serves Scalar or Swagger UI instead of a page of its own ([#126](https://github.com/Emerging-Patterns/thalia/issues/126)) ([c01cdde](https://github.com/Emerging-Patterns/thalia/commit/c01cdde0a5c8058d673a35a0d7a423c2cb659375))

## [0.11.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.10.0...thalia-docs-v0.11.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.60, many requests sent at once no longer hold a core ([#115](https://github.com/Emerging-Patterns/thalia/issues/115)) ([6a3b1e7](https://github.com/Emerging-Patterns/thalia/commit/6a3b1e7f7607f4772f60191ab47f2471c2eed7eb))

## [0.10.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.9.0...thalia-docs-v0.10.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.57, so a thalia server stops cleanly ([#109](https://github.com/Emerging-Patterns/thalia/issues/109)) ([9d484a9](https://github.com/Emerging-Patterns/thalia/commit/9d484a9df671ae5668fd1a14d74c89d15d2ac57d))

## [0.9.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.8.0...thalia-docs-v0.9.0) (2026-12-31)


### Features

* T.cookie, an input read from the Cookie header ([#103](https://github.com/Emerging-Patterns/thalia/issues/103)) ([6e904b2](https://github.com/Emerging-Patterns/thalia/commit/6e904b293b9f72a7f77d8eea0637547975dd0376))

## [0.8.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.7.0...thalia-docs-v0.8.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.54, unfinished requests take a tenth of the memory ([0b5a1e0](https://github.com/Emerging-Patterns/thalia/commit/0b5a1e0439cc82409dedbbef0e3b831c80f06624))

## [0.7.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.6.0...thalia-docs-v0.7.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.53, a log line that can't be written no longer ends the server ([96934cd](https://github.com/Emerging-Patterns/thalia/commit/96934cdf88e7164a46ca7e1986bbf9ce6dc3a7a1))

## [0.6.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.5.0...thalia-docs-v0.6.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.51, a request line is never read as a header ([#83](https://github.com/Emerging-Patterns/thalia/issues/83)) ([b45be26](https://github.com/Emerging-Patterns/thalia/commit/b45be26c3072f73c4971d20afebe0939ebbd798b))

## [0.5.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.4.0...thalia-docs-v0.5.0) (2026-12-31)


### Bug Fixes

* thalia-docs says that a browser can't send a list in a header ([#76](https://github.com/Emerging-Patterns/thalia/issues/76)) ([40f4c46](https://github.com/Emerging-Patterns/thalia/commit/40f4c4697ced3533ba149ea9798f7410ee1159a9))

## [0.4.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.3.0...thalia-docs-v0.4.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.50, a reply's head is written with less copying ([#72](https://github.com/Emerging-Patterns/thalia/issues/72)) ([31f15b7](https://github.com/Emerging-Patterns/thalia/commit/31f15b781599559daacf68085b298ea5db0488bd))

## [0.3.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.2.0...thalia-docs-v0.3.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.49, a request's head is read faster ([#67](https://github.com/Emerging-Patterns/thalia/issues/67)) ([5acae3b](https://github.com/Emerging-Patterns/thalia/commit/5acae3b75dff1633161bf65873d408ef56a1e017))

## [0.2.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-docs-v0.1.0...thalia-docs-v0.2.0) (2026-12-30)


### Features

* T.put, T.patch and T.delete, and docs that work from the first line ([#63](https://github.com/Emerging-Patterns/thalia/issues/63)) ([398065a](https://github.com/Emerging-Patterns/thalia/commit/398065abc02db1177f2b08fa53dbcc167c908db9))

## 0.1.0 (2026-12-30)


### Features

* thalia-docs, a plugin that serves a page to read and try an API ([#52](https://github.com/Emerging-Patterns/thalia/issues/52)) ([e6fc6f9](https://github.com/Emerging-Patterns/thalia/commit/e6fc6f94de426a3532d9c5d25421d9553550e2f2))
