# Changelog

## [0.21.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.20.0...thalia-cors-v0.21.0) (2027-01-02)


### Bug Fixes

* how to import each package from the Bend hub, and a whole sentence that says what each one is ([#161](https://github.com/Emerging-Patterns/thalia/issues/161)) ([21e9299](https://github.com/Emerging-Patterns/thalia/commit/21e92998dbba47d3533a0b94e31b3d48954b9e57))

## [0.20.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.19.0...thalia-cors-v0.20.0) (2026-12-31)


### Bug Fixes

* the docs on plugin order, a second stop signal and cookie inputs ([#149](https://github.com/Emerging-Patterns/thalia/issues/149)) ([bd1b7a5](https://github.com/Emerging-Patterns/thalia/commit/bd1b7a592265b14dcc62746488a19ebabe47075d))


### Performance Improvements

* on ezhttp 0.62, which spends less on each reply ([#153](https://github.com/Emerging-Patterns/thalia/issues/153)) ([2ea937b](https://github.com/Emerging-Patterns/thalia/commit/2ea937b1f286c24af0dcfbf5570503b0530b1759))

## [0.19.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.18.0...thalia-cors-v0.19.0) (2026-12-31)


### Performance Improvements

* on ezhttp 0.61, which reads a request's headers in one pass ([#139](https://github.com/Emerging-Patterns/thalia/issues/139)) ([8a3dd9a](https://github.com/Emerging-Patterns/thalia/commit/8a3dd9a2275a6977868232f8607c78dc98b45721))

## [0.18.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.17.0...thalia-cors-v0.18.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.60, many requests sent at once no longer hold a core ([#115](https://github.com/Emerging-Patterns/thalia/issues/115)) ([6a3b1e7](https://github.com/Emerging-Patterns/thalia/commit/6a3b1e7f7607f4772f60191ab47f2471c2eed7eb))

## [0.17.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.16.0...thalia-cors-v0.17.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.57, so a thalia server stops cleanly ([#109](https://github.com/Emerging-Patterns/thalia/issues/109)) ([9d484a9](https://github.com/Emerging-Patterns/thalia/commit/9d484a9df671ae5668fd1a14d74c89d15d2ac57d))

## [0.16.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.15.0...thalia-cors-v0.16.0) (2026-12-31)


### Bug Fixes

* "*" among the origins allows no cookies (thalia-cors) ([#104](https://github.com/Emerging-Patterns/thalia/issues/104)) ([c376b23](https://github.com/Emerging-Patterns/thalia/commit/c376b2374be0c52d09f6c10a92aa26b40a566477))

## [0.15.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.14.0...thalia-cors-v0.15.0) (2026-12-31)


### Bug Fixes

* a reply has each CORS header once, the plugin's (thalia-cors) ([#97](https://github.com/Emerging-Patterns/thalia/issues/97)) ([44a3525](https://github.com/Emerging-Patterns/thalia/commit/44a3525a3170ff2c4f152d0d3acb581bd0645a9e))

## [0.14.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.13.0...thalia-cors-v0.14.0) (2026-12-31)


### Features

* thalia-cors can expose more headers to a page ([#93](https://github.com/Emerging-Patterns/thalia/issues/93)) ([aefc29d](https://github.com/Emerging-Patterns/thalia/commit/aefc29d0160d02e860118dc409e20c6ef3ddc1df))

## [0.13.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.12.0...thalia-cors-v0.13.0) (2026-12-31)


### Features

* thalia-cors adds its headers to the server's own replies ([#87](https://github.com/Emerging-Patterns/thalia/issues/87)) ([05407b3](https://github.com/Emerging-Patterns/thalia/commit/05407b36200f9835e7f020ef9a5c95f7d5298ed1))

## [0.12.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.11.0...thalia-cors-v0.12.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.51, a request line is never read as a header ([#83](https://github.com/Emerging-Patterns/thalia/issues/83)) ([b45be26](https://github.com/Emerging-Patterns/thalia/commit/b45be26c3072f73c4971d20afebe0939ebbd798b))

## [0.11.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.10.0...thalia-cors-v0.11.0) (2026-12-31)


### Bug Fixes

* thalia-docs says that a browser can't send a list in a header ([#76](https://github.com/Emerging-Patterns/thalia/issues/76)) ([40f4c46](https://github.com/Emerging-Patterns/thalia/commit/40f4c4697ced3533ba149ea9798f7410ee1159a9))

## [0.10.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.9.0...thalia-cors-v0.10.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.50, a reply's head is written with less copying ([#72](https://github.com/Emerging-Patterns/thalia/issues/72)) ([31f15b7](https://github.com/Emerging-Patterns/thalia/commit/31f15b781599559daacf68085b298ea5db0488bd))

## [0.9.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.8.0...thalia-cors-v0.9.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.49, a request's head is read faster ([#67](https://github.com/Emerging-Patterns/thalia/issues/67)) ([5acae3b](https://github.com/Emerging-Patterns/thalia/commit/5acae3b75dff1633161bf65873d408ef56a1e017))

## [0.8.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.7.0...thalia-cors-v0.8.0) (2026-12-30)


### Features

* T.put, T.patch and T.delete, and docs that work from the first line ([#63](https://github.com/Emerging-Patterns/thalia/issues/63)) ([398065a](https://github.com/Emerging-Patterns/thalia/commit/398065abc02db1177f2b08fa53dbcc167c908db9))

## [0.7.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.6.0...thalia-cors-v0.7.0) (2026-12-30)


### Bug Fixes

* thalia-cors says Vary: Origin on the replies without its headers too ([#42](https://github.com/Emerging-Patterns/thalia/issues/42)) ([1988845](https://github.com/Emerging-Patterns/thalia/commit/1988845dfd92c95c7c78a8932b3f5d0c873c7de6))

## [0.6.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.5.0...thalia-cors-v0.6.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.48, a request in many small pieces is read once ([#38](https://github.com/Emerging-Patterns/thalia/issues/38)) ([06580cf](https://github.com/Emerging-Patterns/thalia/commit/06580cfbcad5619f85b6990fe9bd3e46c9a8bf95))

## [0.5.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.4.0...thalia-cors-v0.5.0) (2026-12-30)


### Features

* on ezhttp 0.47, a request's size is limited ([#34](https://github.com/Emerging-Patterns/thalia/issues/34)) ([779c865](https://github.com/Emerging-Patterns/thalia/commit/779c8653a8f808ecf84f3de66cbe465995e1b8e4))

## [0.4.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.3.0...thalia-cors-v0.4.0) (2026-12-30)


### Bug Fixes

* on ezhttp 0.46, a busy client no longer holds up the others ([#33](https://github.com/Emerging-Patterns/thalia/issues/33)) ([e4468f4](https://github.com/Emerging-Patterns/thalia/commit/e4468f498469db5d82512efeb8f72072ddba98d7))

## [0.3.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.2.0...thalia-cors-v0.3.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.45, a reply in ASCII is sent as it is ([#29](https://github.com/Emerging-Patterns/thalia/issues/29)) ([d90d81d](https://github.com/Emerging-Patterns/thalia/commit/d90d81dcf1c0d812b74825d582ba3d0c7ac74a77))

## [0.2.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-cors-v0.1.0...thalia-cors-v0.2.0) (2026-12-30)


### Bug Fixes

* on ezhttp 0.43, a blank line before a request is passed over ([#23](https://github.com/Emerging-Patterns/thalia/issues/23)) ([504aa9d](https://github.com/Emerging-Patterns/thalia/commit/504aa9df97e8db7f290f695209ecbba8df0ce573))

## 0.1.0 (2026-12-30)


### Features

* plugins go around the routes, and thalia-cors is the first ([#16](https://github.com/Emerging-Patterns/thalia/issues/16)) ([037451f](https://github.com/Emerging-Patterns/thalia/commit/037451fc6d42e5f58a212c55c7fe2787ecf0c47f))
