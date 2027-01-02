# Changelog

## [0.32.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.31.0...ezsqlite-v0.32.0) (2027-01-02)


### Bug Fixes

* how to import each package from the Bend hub, and a whole sentence that says what each one is ([#161](https://github.com/Emerging-Patterns/thalia/issues/161)) ([21e9299](https://github.com/Emerging-Patterns/thalia/commit/21e92998dbba47d3533a0b94e31b3d48954b9e57))

## [0.31.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.30.0...ezsqlite-v0.31.0) (2026-12-31)


### Bug Fixes

* many waiting reads no longer make ezsqlite spin, and close refuses none of them ([#154](https://github.com/Emerging-Patterns/thalia/issues/154)) ([b0ea9f5](https://github.com/Emerging-Patterns/thalia/commit/b0ea9f5b2a892cf61b305b1ab5c0675299d21a1c))

## [0.30.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.29.0...ezsqlite-v0.30.0) (2026-12-31)


### Bug Fixes

* a JavaScript build takes a value nested however deep ([#145](https://github.com/Emerging-Patterns/thalia/issues/145)) ([7ecae7d](https://github.com/Emerging-Patterns/thalia/commit/7ecae7dccbd9939ac169695818b40ae1d6184a8b))
* the docs on plugin order, a second stop signal and cookie inputs ([#149](https://github.com/Emerging-Patterns/thalia/issues/149)) ([bd1b7a5](https://github.com/Emerging-Patterns/thalia/commit/bd1b7a592265b14dcc62746488a19ebabe47075d))


### Performance Improvements

* an answer's value is written without a list around each value ([#152](https://github.com/Emerging-Patterns/thalia/issues/152)) ([596d62e](https://github.com/Emerging-Patterns/thalia/commit/596d62ec8f86648f3d2585c9c59fcc53a42eb06c))
* on ezhttp 0.62, which spends less on each reply ([#153](https://github.com/Emerging-Patterns/thalia/issues/153)) ([2ea937b](https://github.com/Emerging-Patterns/thalia/commit/2ea937b1f286c24af0dcfbf5570503b0530b1759))

## [0.29.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.28.0...ezsqlite-v0.29.0) (2026-12-31)


### Features

* ezsqlite says why the database refused, and with which status to answer ([#131](https://github.com/Emerging-Patterns/thalia/issues/131)) ([b90029e](https://github.com/Emerging-Patterns/thalia/commit/b90029e34decd842820979bb6beb26169b4a53a8))
* ezsqlite's Db.stop says no with a status, and Db.answer makes the reply ([#134](https://github.com/Emerging-Patterns/thalia/issues/134)) ([7dd97b6](https://github.com/Emerging-Patterns/thalia/commit/7dd97b6f6d5593a4ba3718dee5eee5ec9bcace89))
* ezsqlite's on_unique and on_foreign make a stop of a taken value or a foreign key ([#142](https://github.com/Emerging-Patterns/thalia/issues/142)) ([f7d212f](https://github.com/Emerging-Patterns/thalia/commit/f7d212f9aa9e6936e051f8d6644c544a50aa863d))


### Bug Fixes

* a JavaScript build lives through long answers and deep values ([#144](https://github.com/Emerging-Patterns/thalia/issues/144)) ([45c2ccc](https://github.com/Emerging-Patterns/thalia/commit/45c2ccc730851cc9de09f8220ef1c34945442b8c))


### Performance Improvements

* on ezhttp 0.61, which reads a request's headers in one pass ([#139](https://github.com/Emerging-Patterns/thalia/issues/139)) ([8a3dd9a](https://github.com/Emerging-Patterns/thalia/commit/8a3dd9a2275a6977868232f8607c78dc98b45721))

## [0.28.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.27.0...ezsqlite-v0.28.0) (2026-12-31)


### Features

* T.map, an object of any names with values of one shape ([#127](https://github.com/Emerging-Patterns/thalia/issues/127)) ([9231d2f](https://github.com/Emerging-Patterns/thalia/commit/9231d2f3717b8d246796e0bf2e56668b64c5fd1f))


### Bug Fixes

* a JavaScript build lives through a large body that is refused ([#129](https://github.com/Emerging-Patterns/thalia/issues/129)) ([fc6c43f](https://github.com/Emerging-Patterns/thalia/commit/fc6c43fbad12baf8b77af7cc3b8e4467475c1026))

## [0.27.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.26.0...ezsqlite-v0.27.0) (2026-12-31)


### Performance Improvements

* a strict record is read straight from the octets ([#123](https://github.com/Emerging-Patterns/thalia/issues/123)) ([eee7efa](https://github.com/Emerging-Patterns/thalia/commit/eee7efa8a1a475116327268d36f5d32b82a9c18d))

## [0.26.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.25.0...ezsqlite-v0.26.0) (2026-12-31)


### Features

* T.omittable, a field that may be left out but not sent as null ([#117](https://github.com/Emerging-Patterns/thalia/issues/117)) ([cc41dcb](https://github.com/Emerging-Patterns/thalia/commit/cc41dcbd21f1fa276060f489b14a1298280b061e))
* T.record.strict, a record that takes no member it has no field for ([#119](https://github.com/Emerging-Patterns/thalia/issues/119)) ([1e1740a](https://github.com/Emerging-Patterns/thalia/commit/1e1740a35a86214dfa268b2c17d3cc41fb8401df))

## [0.25.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.24.0...ezsqlite-v0.25.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.60, many requests sent at once no longer hold a core ([#115](https://github.com/Emerging-Patterns/thalia/issues/115)) ([6a3b1e7](https://github.com/Emerging-Patterns/thalia/commit/6a3b1e7f7607f4772f60191ab47f2471c2eed7eb))

## [0.24.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.23.0...ezsqlite-v0.24.0) (2026-12-31)


### Features

* ezsqlite has ezschema's text.between and date_time ([#111](https://github.com/Emerging-Patterns/thalia/issues/111)) ([48e80ed](https://github.com/Emerging-Patterns/thalia/commit/48e80ed1d005b030d6566c0d3aae60b93498151c))
* ezsqlite's read_slow keeps a reader for the steps that aren't slow ([#113](https://github.com/Emerging-Patterns/thalia/issues/113)) ([3a0e92c](https://github.com/Emerging-Patterns/thalia/commit/3a0e92c8d5a1d43aed832d520685a05dc414f3d7))


### Bug Fixes

* ezsqlite answers a step asked for after close, and two closes at once both end ([#114](https://github.com/Emerging-Patterns/thalia/issues/114)) ([9c15952](https://github.com/Emerging-Patterns/thalia/commit/9c159522bbd4f5743233615651914ec6dc2242f9))

## [0.23.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.22.0...ezsqlite-v0.23.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.57, so a thalia server stops cleanly ([#109](https://github.com/Emerging-Patterns/thalia/issues/109)) ([9d484a9](https://github.com/Emerging-Patterns/thalia/commit/9d484a9df671ae5668fd1a14d74c89d15d2ac57d))

## [0.22.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.21.0...ezsqlite-v0.22.0) (2026-12-31)


### Features

* reading steps of ezsqlite run beside each other, on two connections ([#107](https://github.com/Emerging-Patterns/thalia/issues/107)) ([2f589d7](https://github.com/Emerging-Patterns/thalia/commit/2f589d7530ff344d072e72df62ce006b27cc9a5c))

## [0.21.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.20.0...ezsqlite-v0.21.0) (2026-12-31)


### Bug Fixes

* a field that may be missing and null says null once in a schema ([#101](https://github.com/Emerging-Patterns/thalia/issues/101)) ([18cb8c9](https://github.com/Emerging-Patterns/thalia/commit/18cb8c92fd151d4fb6256ca6f901a79f974abe35))

## [0.20.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.19.0...ezsqlite-v0.20.0) (2026-12-31)


### Bug Fixes

* on ezhttp 0.54, unfinished requests take a tenth of the memory ([0b5a1e0](https://github.com/Emerging-Patterns/thalia/commit/0b5a1e0439cc82409dedbbef0e3b831c80f06624))

## [0.19.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.18.0...ezsqlite-v0.19.0) (2026-12-31)


### Performance Improvements

* a connection keeps its prepared statements ([#90](https://github.com/Emerging-Patterns/thalia/issues/90)) ([4bc8b06](https://github.com/Emerging-Patterns/thalia/commit/4bc8b06967a22ea5195d315c43af352a460aaff9))

## [0.18.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.17.0...ezsqlite-v0.18.0) (2026-12-31)


### ⚠ BREAKING CHANGES

* a body that isn't labelled as JSON is refused with 415 ([#84](https://github.com/Emerging-Patterns/thalia/issues/84))

### Features

* a body that isn't labelled as JSON is refused with 415 ([#84](https://github.com/Emerging-Patterns/thalia/issues/84)) ([1e415d8](https://github.com/Emerging-Patterns/thalia/commit/1e415d85806979e9c0a0cb248d284b1b035b441d))

## [0.17.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.16.0...ezsqlite-v0.17.0) (2026-12-31)


### Bug Fixes

* a server's database and statement ids no longer run out ([#82](https://github.com/Emerging-Patterns/thalia/issues/82)) ([e15176a](https://github.com/Emerging-Patterns/thalia/commit/e15176a346f3cb7cd3b97fa7e8004f8f646658a7))
* on ezhttp 0.51, a request line is never read as a header ([#83](https://github.com/Emerging-Patterns/thalia/issues/83)) ([b45be26](https://github.com/Emerging-Patterns/thalia/commit/b45be26c3072f73c4971d20afebe0939ebbd798b))


### Performance Improvements

* a refused list is no longer read twice ([#80](https://github.com/Emerging-Patterns/thalia/issues/80)) ([7a01102](https://github.com/Emerging-Patterns/thalia/commit/7a01102ae770320e33610ddc099982a6c3d304bc))

## [0.16.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.15.0...ezsqlite-v0.16.0) (2026-12-31)


### Performance Improvements

* a slow SQLite query no longer holds up other requests ([#78](https://github.com/Emerging-Patterns/thalia/issues/78)) ([acb49d1](https://github.com/Emerging-Patterns/thalia/commit/acb49d1dfa429009d4d10329a0f0cb3ab391179f))

## [0.15.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.14.0...ezsqlite-v0.15.0) (2026-12-31)


### Features

* texts of a length, and date-times ([#77](https://github.com/Emerging-Patterns/thalia/issues/77)) ([3ec48f6](https://github.com/Emerging-Patterns/thalia/commit/3ec48f61ce3c446dc3b1c8278a54338d6798f88c))


### Bug Fixes

* a null can clear an optional field, and a body that isn't UTF-8 is refused ([0695ecc](https://github.com/Emerging-Patterns/thalia/commit/0695ecc69d7fee6ef7f87d7b4f2ecd640dd7ac82))
* ezsqlite opens with more than 41 queries ([#74](https://github.com/Emerging-Patterns/thalia/issues/74)) ([3cb54a9](https://github.com/Emerging-Patterns/thalia/commit/3cb54a970501e813c8a25186c8d47ab067762707))

## [0.14.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.13.0...ezsqlite-v0.14.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.50, a reply's head is written with less copying ([#72](https://github.com/Emerging-Patterns/thalia/issues/72)) ([31f15b7](https://github.com/Emerging-Patterns/thalia/commit/31f15b781599559daacf68085b298ea5db0488bd))

## [0.13.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.12.0...ezsqlite-v0.13.0) (2026-12-30)


### Performance Improvements

* on ezhttp 0.49, a request's head is read faster ([#67](https://github.com/Emerging-Patterns/thalia/issues/67)) ([5acae3b](https://github.com/Emerging-Patterns/thalia/commit/5acae3b75dff1633161bf65873d408ef56a1e017))

## [0.12.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.11.0...ezsqlite-v0.12.0) (2026-12-30)


### Performance Improvements

* a JSON body's members are read in any order ([#65](https://github.com/Emerging-Patterns/thalia/issues/65)) ([a4bbe97](https://github.com/Emerging-Patterns/thalia/commit/a4bbe978c1eb2eb83806ff717d8f58abc67a80aa))

## [0.11.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.10.0...ezsqlite-v0.11.0) (2026-12-30)


### Features

* T.put, T.patch and T.delete, and docs that work from the first line ([#63](https://github.com/Emerging-Patterns/thalia/issues/63)) ([398065a](https://github.com/Emerging-Patterns/thalia/commit/398065abc02db1177f2b08fa53dbcc167c908db9))

## [0.10.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.9.0...ezsqlite-v0.10.0) (2026-12-30)


### Performance Improvements

* on ezjson 1.14, an answer's text is written faster ([#57](https://github.com/Emerging-Patterns/thalia/issues/57)) ([650dc91](https://github.com/Emerging-Patterns/thalia/commit/650dc913094f48f4e40ffa26bd42c00c2cf8101e))

## [0.9.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.8.0...ezsqlite-v0.9.0) (2026-12-30)


### Performance Improvements

* a JSON body is read straight from its octets ([#55](https://github.com/Emerging-Patterns/thalia/issues/55)) ([554aa65](https://github.com/Emerging-Patterns/thalia/commit/554aa65d991d43d2ae876003f363b326ebec56ff))

## [0.8.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.7.0...ezsqlite-v0.8.0) (2026-12-30)


### Bug Fixes

* ezsqlite's kill test reads the tables only once they are there ([#49](https://github.com/Emerging-Patterns/thalia/issues/49)) ([8877a40](https://github.com/Emerging-Patterns/thalia/commit/8877a40b38207f10a120bfb92a5f2e2505fddfef))

## [0.7.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.6.0...ezsqlite-v0.7.0) (2026-12-30)


### Bug Fixes

* /openapi.json says how far a whole number goes ([#41](https://github.com/Emerging-Patterns/thalia/issues/41)) ([341a9f8](https://github.com/Emerging-Patterns/thalia/commit/341a9f8511f3687d7a4e59c063a6747ef81ebddc))

## [0.6.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.5.0...ezsqlite-v0.6.0) (2026-12-30)


### ⚠ BREAKING CHANGES

* a JSON body that repeats a declared name is refused ([#39](https://github.com/Emerging-Patterns/thalia/issues/39))

### Features

* a JSON body that repeats a declared name is refused ([#39](https://github.com/Emerging-Patterns/thalia/issues/39)) ([5e420e7](https://github.com/Emerging-Patterns/thalia/commit/5e420e7f19f346610afe809e50f0ee5912268808))

## [0.5.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.4.0...ezsqlite-v0.5.0) (2026-12-30)


### Performance Improvements

* a record's fields are read in turn from a body that has them so ([#32](https://github.com/Emerging-Patterns/thalia/issues/32)) ([b77a1f0](https://github.com/Emerging-Patterns/thalia/commit/b77a1f0489d9b4830b451161b28a6d160d992aad))

## [0.4.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.3.0...ezsqlite-v0.4.0) (2026-12-30)


### Bug Fixes

* a number too large to write out is not told as a fraction ([#25](https://github.com/Emerging-Patterns/thalia/issues/25)) ([269a756](https://github.com/Emerging-Patterns/thalia/commit/269a75636fbd09be769ae8eb6a0f7460cc2123f7))

## [0.3.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.2.0...ezsqlite-v0.3.0) (2026-12-30)


### Features

* a body that fits is read without what an error is told with ([#17](https://github.com/Emerging-Patterns/thalia/issues/17)) ([3de4976](https://github.com/Emerging-Patterns/thalia/commit/3de4976951adbd1517ff55aeed7aa36924c5d4cb))
* an answer that any value of its shape fits isn't read again ([#13](https://github.com/Emerging-Patterns/thalia/issues/13)) ([1e60f19](https://github.com/Emerging-Patterns/thalia/commit/1e60f1903c9e1c6554c28392fdc44fd56eea61cd))

## [0.2.0](https://github.com/Emerging-Patterns/thalia/compare/ezsqlite-v0.1.0...ezsqlite-v0.2.0) (2026-12-30)


### ⚠ BREAKING CHANGES

* a request's body is taken as its octets ([#12](https://github.com/Emerging-Patterns/thalia/issues/12))

### Features

* a request's body is taken as its octets ([#12](https://github.com/Emerging-Patterns/thalia/issues/12)) ([4f86b86](https://github.com/Emerging-Patterns/thalia/commit/4f86b8681a8ce41d6ef72a961171b51750cf155e))


### Performance Improvements

* **ezschema:** a record's members are looked up once ([#9](https://github.com/Emerging-Patterns/thalia/issues/9)) ([551292c](https://github.com/Emerging-Patterns/thalia/commit/551292c88190221a00c6cbe95242a8ec5a97f4d9))

## 0.1.0 (2026-12-30)


### Features

* ezschema and ezsqlite, packages of their own beside thalia ([#4](https://github.com/Emerging-Patterns/thalia/issues/4)) ([f0fdd2a](https://github.com/Emerging-Patterns/thalia/commit/f0fdd2a4ff18fa2b0119e44361b8fc3954afa6c4))
