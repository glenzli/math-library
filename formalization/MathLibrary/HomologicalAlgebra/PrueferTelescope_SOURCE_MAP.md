# Prüfer 2-primary telescope and dyadic quotient

- Exact source: [books/homological-algebra/14_homotopy_colimits_and_compactness.md:118–122](../../../books/homological-algebra/14_homotopy_colimits_and_compactness.md#L118-L122), SHA256 `05bc6a596ff1c63beb1ecb8c69dd75fef023c508d2b936d78f8c0593f2829ae4`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:368–372](../../../books/homological-algebra/SOLUTIONS.md#L368-L372), SHA256 `5edc1beb89ead4c8f38ebc980069d3a2d684ff558d046a1b2bd648ebc12df51b`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and specifically relevant context byte-identical.
- Context SHA256: 7–26 `788c8688e8b51cb08ef4c1bb912f22dd9ceb396e98075b2d8a70f002b05ca3f9`, 34–52 `9665096301fae1c0691a84318eddfa540d67b4b5c4aae72e0807a21a4f909f46`.

## Mathematical scope

原题118–122、题解368–372和直接相关上下文7–26、34–52，在固定 HEAD、独立数学审核 R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。依赖独立已验收冻结的 NilpotentShiftTelescope（树 1b7ce0298d21575b7ddbeae6d4a3496af02f4ffe，模块SHA 9ae908814f817b264384e15ef06f0ef6fa0e2d2b4d6dc5273da2118f56b967fd）给出的实际复形直和、右移、1−σ 及标准映射锥区别三角；CyclicRightDerivedInjective（树 29f43249ccd6a30343d25e8914ca8ff5cc1a73b1，模块SHA e713123579f72ecb89368647e8f399785e87213f0b9e2aa328ac4a25e9e58808）中的实际有理数模整数圈及有限循环群单射。其精确源码在冻结树和当前工作树一致。直接构造有限支撑模真正的 1−shift 线性映射，按坐标递推证明它单射；关系商里相邻层代表可向后搬移，任意有限支撑代表可整理到单一层。因此任意相容单射族的有限支撑和映射核恰为 1−shift 的像，目标若由各层穷尽则映射满。对本题，每层为真实 ZMod(2^(n+1))，ZMod.lift 构造实际整数乘二的转移并核证代表公式；在 AddCircle(1:Q) 内取所有被正二次幂杀灭的真正子模，各层映入该子模且单射、相容、穷尽，得到真实短正合列 0→⊕level→⊕level→pruefer→0。实际二进有理数子模经有理数约化模整数的原像定义，dyadicRationals_mem_iff 证明其元素恰为 a/2^(n+1)；整数嵌入、满约化及核等于整数像严格证明。真实模商 dyadicQuotient 即 Z[1/2]/Z，构造实际线性同构到 pruefer，代表公式逐字对应原题。实际每层 single cochain degree 0、每个箭头实际单集映射；直和 total 在次数零之外的对象为零，次数零同构实际有限支撑和，各层包含、shift 及 difference 的次数零公式真实验证。totalH0、totalH0_difference 给出实际同调比较。真正 derived mappingCone triangle 的长正合列，结合 H0(1−σ) 单射及相邻的零上同调，证明所有 i≠0 的实际 telescope 上同调零；零次得到实际短正合列 row_shortExact。由真实余核泛性质 transport 到 moduleSequence 的末端，构造真实 telDerivedH0 与目标商模同构，严格验证第二箭头与有限支撑和映射相容；通过 Mathlib homologyFunctorFactors 得实际 tel.homology 0 ≅ pruefer ≅ dyadicQuotient。layerToTel 是实际单层包含后复合锥的第二箭头，layerToTel_homology 精确证明其上同调映入 Prüfer 目标恰为 levelInclusion；layerToTel_intCast 和 layerToTel_dyadic 对真实上同调元素给出原题的整数代表送到 a/2^(n+1)+Z 的公式，后者是字面真实模商类而非仅有相同抽象群结构。原题完整，不冒认一般导出同调望远镜与逐次直极限比较或紧性定理。

## Verification

All 88 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
