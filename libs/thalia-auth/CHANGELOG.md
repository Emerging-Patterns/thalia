# Changelog

## [0.19.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.18.0...thalia-auth-v0.19.0) (2027-01-02)


### Bug Fixes

* how to import each package from the Bend hub, and a whole sentence that says what each one is ([#161](https://github.com/Emerging-Patterns/thalia/issues/161)) ([21e9299](https://github.com/Emerging-Patterns/thalia/commit/21e92998dbba47d3533a0b94e31b3d48954b9e57))

## [0.18.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.17.0...thalia-auth-v0.18.0) (2026-12-31)


### Features

* thalia-auth can open single routes by their ids ([#147](https://github.com/Emerging-Patterns/thalia/issues/147)) ([130a4bc](https://github.com/Emerging-Patterns/thalia/commit/130a4bc752b066fea4817b7f92324cf2754f0b53))
* thalia-auth's 401 takes the app's body, in the document too ([#148](https://github.com/Emerging-Patterns/thalia/issues/148)) ([28e0121](https://github.com/Emerging-Patterns/thalia/commit/28e0121f0aec69db7c33651db4bcb42644c10b54))


### Bug Fixes

* a JavaScript build takes a value nested however deep ([#145](https://github.com/Emerging-Patterns/thalia/issues/145)) ([7ecae7d](https://github.com/Emerging-Patterns/thalia/commit/7ecae7dccbd9939ac169695818b40ae1d6184a8b))
* the docs on plugin order, a second stop signal and cookie inputs ([#149](https://github.com/Emerging-Patterns/thalia/issues/149)) ([bd1b7a5](https://github.com/Emerging-Patterns/thalia/commit/bd1b7a592265b14dcc62746488a19ebabe47075d))


### Performance Improvements

* on ezhttp 0.62, which spends less on each reply ([#153](https://github.com/Emerging-Patterns/thalia/issues/153)) ([2ea937b](https://github.com/Emerging-Patterns/thalia/commit/2ea937b1f286c24af0dcfbf5570503b0530b1759))

## [0.17.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.16.0...thalia-auth-v0.17.0) (2026-12-31)


### Bug Fixes

* thalia-auth's 401 is in the document beside a route's own ([#140](https://github.com/Emerging-Patterns/thalia/issues/140)) ([94f3b2f](https://github.com/Emerging-Patterns/thalia/commit/94f3b2f55623f44b6f6f75837d67a702de77ce5d))


### Performance Improvements

* on ezhttp 0.61, which reads a request's headers in one pass ([#139](https://github.com/Emerging-Patterns/thalia/issues/139)) ([8a3dd9a](https://github.com/Emerging-Patterns/thalia/commit/8a3dd9a2275a6977868232f8607c78dc98b45721))

## [0.16.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.15.0...thalia-auth-v0.16.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.60, many requests sent at once no longer hold a core ([#115](https://github.com/Emerging-Patterns/thalia/issues/115)) ([6a3b1e7](https://github.com/Emerging-Patterns/thalia/commit/6a3b1e7f7607f4772f60191ab47f2471c2eed7eb))

## [0.15.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.14.0...thalia-auth-v0.15.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.57, so a thalia server stops cleanly ([#109](https://github.com/Emerging-Patterns/thalia/issues/109)) ([9d484a9](https://github.com/Emerging-Patterns/thalia/commit/9d484a9df671ae5668fd1a14d74c89d15d2ac57d))

## [0.14.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.13.0...thalia-auth-v0.14.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.54, unfinished requests take a tenth of the memory ([0b5a1e0](https://github.com/Emerging-Patterns/thalia/commit/0b5a1e0439cc82409dedbbef0e3b831c80f06624))

## [0.13.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.12.0...thalia-auth-v0.13.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.53, a log line that can't be written no longer ends the server ([96934cd](https://github.com/Emerging-Patterns/thalia/commit/96934cdf88e7164a46ca7e1986bbf9ce6dc3a7a1))

## [0.12.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.11.0...thalia-auth-v0.12.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.51, a request line is never read as a header ([#83](https://github.com/Emerging-Patterns/thalia/issues/83)) ([b45be26](https://github.com/Emerging-Patterns/thalia/commit/b45be26c3072f73c4971d20afebe0939ebbd798b))

## [0.11.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.10.0...thalia-auth-v0.11.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.50, a reply's head is written with less copying ([#72](https://github.com/Emerging-Patterns/thalia/issues/72)) ([31f15b7](https://github.com/Emerging-Patterns/thalia/commit/31f15b781599559daacf68085b298ea5db0488bd))

## [0.10.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.9.0...thalia-auth-v0.10.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.49, a request's head is read faster ([#67](https://github.com/Emerging-Patterns/thalia/issues/67)) ([5acae3b](https://github.com/Emerging-Patterns/thalia/commit/5acae3b75dff1633161bf65873d408ef56a1e017))

## [0.9.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.8.0...thalia-auth-v0.9.0) (2026-12-30)


### Features

* T.put, T.patch and T.delete, and docs that work from the first line ([#63](https://github.com/Emerging-Patterns/thalia/issues/63)) ([398065a](https://github.com/Emerging-Patterns/thalia/commit/398065abc02db1177f2b08fa53dbcc167c908db9))

## [0.8.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.7.0...thalia-auth-v0.8.0) (2026-12-30)


### Performance Improvements

* on ezjson 1.14, an answer's text is written faster ([#57](https://github.com/Emerging-Patterns/thalia/issues/57)) ([650dc91](https://github.com/Emerging-Patterns/thalia/commit/650dc913094f48f4e40ffa26bd42c00c2cf8101e))

## [0.7.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.6.0...thalia-auth-v0.7.0) (2026-12-30)


### Performance Improvements

* a JSON body is read straight from its octets ([#55](https://github.com/Emerging-Patterns/thalia/issues/55)) ([554aa65](https://github.com/Emerging-Patterns/thalia/commit/554aa65d991d43d2ae876003f363b326ebec56ff))

## [0.6.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.5.0...thalia-auth-v0.6.0) (2026-12-30)


### Features

* an open entry of thalia-auth may name its method ([#44](https://github.com/Emerging-Patterns/thalia/issues/44)) ([cd75555](https://github.com/Emerging-Patterns/thalia/commit/cd75555f74f7fdabdd95236f27071a2fc1b2bbbb))

## [0.5.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.4.0...thalia-auth-v0.5.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.48, a request in many small pieces is read once ([#38](https://github.com/Emerging-Patterns/thalia/issues/38)) ([06580cf](https://github.com/Emerging-Patterns/thalia/commit/06580cfbcad5619f85b6990fe9bd3e46c9a8bf95))

## [0.4.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.3.0...thalia-auth-v0.4.0) (2026-12-30)


### Features

* on ezhttp 0.47, a request's size is limited ([#34](https://github.com/Emerging-Patterns/thalia/issues/34)) ([779c865](https://github.com/Emerging-Patterns/thalia/commit/779c8653a8f808ecf84f3de66cbe465995e1b8e4))
* thalia-auth's documented has /openapi.json say where a token is needed ([#36](https://github.com/Emerging-Patterns/thalia/issues/36)) ([0adefe6](https://github.com/Emerging-Patterns/thalia/commit/0adefe64fd3f00e6dccf6a23fe8aafca6418a88d))

## [0.3.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.2.0...thalia-auth-v0.3.0) (2026-12-30)


### Bug Fixes

* on ezhttp 0.46, a busy client no longer holds up the others ([#33](https://github.com/Emerging-Patterns/thalia/issues/33)) ([e4468f4](https://github.com/Emerging-Patterns/thalia/commit/e4468f498469db5d82512efeb8f72072ddba98d7))

## [0.2.0](https://github.com/Emerging-Patterns/thalia/compare/thalia-auth-v0.1.0...thalia-auth-v0.2.0) (2026-12-30)


### Bug Fixes

* thalia-auth takes a token after more than one space ([#28](https://github.com/Emerging-Patterns/thalia/issues/28)) ([bc56459](https://github.com/Emerging-Patterns/thalia/commit/bc564592881fde50281fd0da9672fc184ae6b13d))


### Performance Improvements

* on ezhttp 0.45, a reply in ASCII is sent as it is ([#29](https://github.com/Emerging-Patterns/thalia/issues/29)) ([d90d81d](https://github.com/Emerging-Patterns/thalia/commit/d90d81dcf1c0d812b74825d582ba3d0c7ac74a77))

## 0.1.0 (2026-12-30)


### Features

* thalia-auth, a plugin that asks for a bearer token ([#20](https://github.com/Emerging-Patterns/thalia/issues/20)) ([133aed0](https://github.com/Emerging-Patterns/thalia/commit/133aed0cea8a33a5b9d61ad2cad3bdf064983b54))


### Bug Fixes

* on ezhttp 0.43, a blank line before a request is passed over ([#23](https://github.com/Emerging-Patterns/thalia/issues/23)) ([504aa9d](https://github.com/Emerging-Patterns/thalia/commit/504aa9df97e8db7f290f695209ecbba8df0ce573))
