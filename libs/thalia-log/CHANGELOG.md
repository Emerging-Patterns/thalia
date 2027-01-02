# Changelog

## [0.15.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.14.0...thalia-log-v0.15.0) (2027-01-02)


### Bug Fixes

* how to import each package from the Bend hub, and a whole sentence that says what each one is ([#161](https://github.com/Emerging-Patterns/thalia/issues/161)) ([21e9299](https://github.com/Emerging-Patterns/thalia/commit/21e92998dbba47d3533a0b94e31b3d48954b9e57))

## [0.14.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.13.0...thalia-log-v0.14.0) (2026-12-31)


### Performance Improvements

* on ezhttp 0.62, which spends less on each reply ([#153](https://github.com/Emerging-Patterns/thalia/issues/153)) ([2ea937b](https://github.com/Emerging-Patterns/thalia/commit/2ea937b1f286c24af0dcfbf5570503b0530b1759))

## [0.13.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.12.0...thalia-log-v0.13.0) (2026-12-31)


### Performance Improvements

* on ezhttp 0.61, which reads a request's headers in one pass ([#139](https://github.com/Emerging-Patterns/thalia/issues/139)) ([8a3dd9a](https://github.com/Emerging-Patterns/thalia/commit/8a3dd9a2275a6977868232f8607c78dc98b45721))

## [0.12.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.11.0...thalia-log-v0.12.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.60, many requests sent at once no longer hold a core ([#115](https://github.com/Emerging-Patterns/thalia/issues/115)) ([6a3b1e7](https://github.com/Emerging-Patterns/thalia/commit/6a3b1e7f7607f4772f60191ab47f2471c2eed7eb))

## [0.11.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.10.0...thalia-log-v0.11.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.57, so a thalia server stops cleanly ([#109](https://github.com/Emerging-Patterns/thalia/issues/109)) ([9d484a9](https://github.com/Emerging-Patterns/thalia/commit/9d484a9df671ae5668fd1a14d74c89d15d2ac57d))

## [0.10.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.9.0...thalia-log-v0.10.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.54, unfinished requests take a tenth of the memory ([0b5a1e0](https://github.com/Emerging-Patterns/thalia/commit/0b5a1e0439cc82409dedbbef0e3b831c80f06624))

## [0.9.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.8.0...thalia-log-v0.9.0) (2026-12-31)


### Bug Fixes

* thalia-log's line is dropped when stdout can't take it ([#89](https://github.com/Emerging-Patterns/thalia/issues/89)) ([8150346](https://github.com/Emerging-Patterns/thalia/commit/81503467d9d4a41573ca4bcd1e7955b74829d187))

## [0.8.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.7.0...thalia-log-v0.8.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.51, a request line is never read as a header ([#83](https://github.com/Emerging-Patterns/thalia/issues/83)) ([b45be26](https://github.com/Emerging-Patterns/thalia/commit/b45be26c3072f73c4971d20afebe0939ebbd798b))

## [0.7.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.6.0...thalia-log-v0.7.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.50, a reply's head is written with less copying ([#72](https://github.com/Emerging-Patterns/thalia/issues/72)) ([31f15b7](https://github.com/Emerging-Patterns/thalia/commit/31f15b781599559daacf68085b298ea5db0488bd))

## [0.6.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.5.0...thalia-log-v0.6.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.49, a request's head is read faster ([#67](https://github.com/Emerging-Patterns/thalia/issues/67)) ([5acae3b](https://github.com/Emerging-Patterns/thalia/commit/5acae3b75dff1633161bf65873d408ef56a1e017))

## [0.5.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.4.0...thalia-log-v0.5.0) (2026-12-30)


### Features

* T.put, T.patch and T.delete, and docs that work from the first line ([#63](https://github.com/Emerging-Patterns/thalia/issues/63)) ([398065a](https://github.com/Emerging-Patterns/thalia/commit/398065abc02db1177f2b08fa53dbcc167c908db9))

## [0.4.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.3.0...thalia-log-v0.4.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.48, a request in many small pieces is read once ([#38](https://github.com/Emerging-Patterns/thalia/issues/38)) ([06580cf](https://github.com/Emerging-Patterns/thalia/commit/06580cfbcad5619f85b6990fe9bd3e46c9a8bf95))

## [0.3.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.2.0...thalia-log-v0.3.0) (2026-12-30)


### Features

* on ezhttp 0.47, a request's size is limited ([#34](https://github.com/Emerging-Patterns/thalia/issues/34)) ([779c865](https://github.com/Emerging-Patterns/thalia/commit/779c8653a8f808ecf84f3de66cbe465995e1b8e4))

## [0.2.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-log-v0.1.0...thalia-log-v0.2.0) (2026-12-30)


### Bug Fixes

* on ezhttp 0.46, a busy client no longer holds up the others ([#33](https://github.com/Emerging-Patterns/thalia/issues/33)) ([e4468f4](https://github.com/Emerging-Patterns/thalia/commit/e4468f498469db5d82512efeb8f72072ddba98d7))

## 0.1.0 (2026-12-30)


### Features

* thalia-log, a plugin that writes a line for each request ([#24](https://github.com/Emerging-Patterns/thalia/issues/24)) ([3c5cf44](https://github.com/Emerging-Patterns/thalia/commit/3c5cf4450c9c9abc92b0d78309c4a95b756593cf))


### Performance Improvements

* on ezhttp 0.45, a reply in ASCII is sent as it is ([#29](https://github.com/Emerging-Patterns/thalia/issues/29)) ([d90d81d](https://github.com/Emerging-Patterns/thalia/commit/d90d81dcf1c0d812b74825d582ba3d0c7ac74a77))
