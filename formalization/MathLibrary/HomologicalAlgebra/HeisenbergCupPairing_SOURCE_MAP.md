# Heisenberg 李代数平凡系数上同调的真正楔积与配对（练习29.3）

来源：《同调代数》第29章 [练习29.3](../../../books/homological-algebra/29_lie_algebra_cohomology_products_and_coefficients.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，79–83行，`ch29-ex03`，区间 SHA256 `9c328466d7dca2fbeebd87d05585ef441e8d08900478db8d5006ad7e5bce9d1f`，整章 SHA256 `99a8e2144330c682744c9a6bb4a3a01c6853397aa05732856de23a56e8858910`。

配对 [练习29.3 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十九章)，1025–1029行，`ch29-ex03-answer`，区间 SHA256 `7c24d1581a675c5b55c804401cef8ccff21e6de7b84f911ecd23222c66357e94`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文例29.2 的42–54行区间 SHA256 `e5aff4ae851c2e0dca3f2457786a0541de63fe6016bdec0d2bf0b0627a4e6a12`。三个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前逐字一致。

[Lean 源码](HeisenbergCupPairing.lean) · [局部来源索引](HeisenbergCupPairing_SOURCE_INDEX.jsonl)

## 真实 CE 上同调对象

- 直接复用已严格独立验证且本地冻结的 `HeisenbergTwistedCohomology.lean`（WorkResult tree `268fa4f38650f9f35ff94600a70df878a1751452`，源 SHA256 `db455f1954aa03ab71edd96c30b32473a81a78fd42878beaabfdd81c191ce6e1`），实际取 λ=0。前置定义实际 LieAlgebra、外幂真实线性对偶及 CE 真微分，逐任意上链及实际输入的带符号公式。当前文件未改变前置。 `D0_zero/D2_zero` 真实微分零；`closed1_iff/boundary2_iff` 分别给实际一次核是第3坐标零、实际二次边界是后两坐标零。
- `H1ZIso/H2QIso/H3Iso` 从实际 CE 的真正短复形同调给出真实一次核、真实二次边界商、真实三次外幂的对偶。 `Z1Coord/Q2Coord` 使用实际核及商映射求出真线性同构，`H1Coord/H2Coord/H3Coord` 是实际同调坐标，不是把代数组替换为另一个猜测维数相同的结构。

## 真实楔积的良定义性、所求配对及不能生成

- `wedge11/wedge12` 定义真正外幂对偶形式，`wedge11_formula/wedge12_formula` 对任意输入向量和真实上链证明源中的带符号楔积展开公式。 `cup11` 使用唯一一次闭元代表，在实际二次商中取真楔积的类；`cup11_zero` 证明任意两个一次真同调类乘积为零。 `wedge12_boundary_zero` 证明闭一次形式与任意实际二次边界的楔积为零；`wedge12Quot` 因此通过实际商的 liftQ 下传；`cup12/cup12Bilinear` 是实际双线性配对，`cup12_class2` 核验和任意真实二上链的楔积同调类一致。
- `ha,hb` 是真实对偶 a,b 的闭元同调类，`hac,hbc` 是实际 a∧c、b∧c 的边界商类，`habc` 是真实 a∧b∧c 同调类。`H1Basis_pair/H2Basis_pair` 核验它们为实际线性基，`H2_nonzero/H3_nonzero` 证明真实非零。
- `pairing_matrix` 核验上述真实双线性上同调配对的矩阵四项：0、[a∧b∧c]、−[a∧b∧c]、0。 `degreeTwoProducts_span_bot/degreeTwo_not_generated` 证明任意一次类乘积生成的二次线性空间为零且严格小于实际 H²，因此无法由一次类生成。

完整核验原题配对答案中的实际数学结论；未另声称一般 CE 与 Ext 乘积比较，或构造所有次数的普遍乘法。独立本地冻结，06:00以后不提交不推送。
