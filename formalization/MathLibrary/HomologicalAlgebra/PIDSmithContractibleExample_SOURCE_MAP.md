# 整数 Smith 二项块、秩障碍与真实同伦等价（练习34.4）

来源：《同调代数》第34章 [练习34.4](../../../books/homological-algebra/34_pid_chain_smith_blocks_and_homotopy_classification.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，74–78行，`ch34-ex04`，区间 SHA256 `a38dec2925409e53c41043b18f639ec660b8a862dee94b7b91ccec1f1f86f8`，整章 SHA256 `235bed8d65ba94fdb7006366b7b033a23c1c83470b6e2bffe20636bbc5f7e668`。

配对 [练习34.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十四章)，同固定修订1231–1235行，`ch34-ex04-answer`，区间 SHA256 `6f3b8ca92b4de6a84419328f97c4f16b239e26561f7fa512c873894f7a8a16e1`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。引用二项块定义与单位块可缩的17–22行区间 SHA256 `4f35d3c82b1a3ec7ac1715c95223b0ff50c6dc263b768620864646ce5e9489ae`。三个精确块均与固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）及当前逐字相同。

[Lean 源码](PIDSmithContractibleExample.lean) · [局部来源索引](PIDSmithContractibleExample_SOURCE_INDEX.jsonl)

- `D a b` 是实际两项整数自由链复形，两个非零链次均 ℤ²，真实微分为对角矩阵 diag(a,b)。四条实际链包含/投影 `iL/iR/pL/pR`、真实同块恒等与交叉零、`total` 逐次证明；`bicone/bilimit/diagBiprodIso` 由此得真正 Mathlib 二元双积的链同构 D(a,b)≅P₀(a)⊞P₀(b)，并非仅以缩写代替直和对象。
- `originalMatrix` 为真实整数矩阵 diag(3,4)，`original_entry_gcd` 核证四个一阶子式的最大公约数1，`original_matrix_det` 核证二阶行列式12。`V` 与 `U` 是显式真整数线性基变换，V 的列为(−1,1)、(4,−3)，U 的列为(−3,4)、(1,−1)，两行列式均−1，真实整线性逆给出。`actual_smith_identity` 核证真实微分 diag(3,4)·V=U·diag(1,12)，`actual_smith_inverse_identity` 核证逆向微分交换。因此 `smithForward/Backward` 为实际链映射互逆，`smithIso` 及 `smithBiprodIso` 核证真正 P₀(3)⊞P₀(4)≅P₀(1)⊞P₀(12)。既核证 Smith 不变量又直接构造基变换，不假定一般 Smith 理论得结论。
- `single_ranks/double_ranks` 分别核证真实两个非零链次的秩是(1,1)和(2,2)。`no_chain_iso` 从假定真实链同构诱导的零次线性等价及自然秩不变量推出矛盾，严格排除 P₀(12) 与原对角双块链同构，区别于同伦等价。
- `unitContraction` 是 P₀(1) 的实际 Homotopy(恒等,零)，唯一有效分量由低到高次是整数模恒等。`removeUnitHomotopy` 在 D(1,12) 真实第一坐标构造 Homotopy(恒等,第二块投影后包含)；`removeUnitEquiv` 由真实投影包含及其同伦构造真正 HomotopyEquiv D(1,12) P₀(12)。`trueHomotopyEquiv` 将上述实际 Smith 链同构与该收缩复合，得到题面 P₀(3)⊞P₀(4) 和 P₀(12) 的真实同伦等价。
- `H0_single` 复用实际整数循环余核到 ZMod12 的零次同调同构；`H0_double` 用真实同伦等价诱导的同调同构给出原双块 H₀≅ZMod12。完整核证原具体练习与答案的两种不同结论、Smith 不变量、收缩块和真实零次同调。

精确此前本地冻结依赖（后续独立验收须按实际依赖顺序编译）：`PIDGhostCompositionExamples.lean` tree `356782875f8381283b943487e4c580169efbd3ee`，SHA `3a225847b825cd86cde20a9878061abe59006ea6bd5852f5f7a02081ec241841`；`PIDMixedModuliHomotopy.lean` tree `76d5e23e3f388ced7b0b15cb752a326769ef1a7a`，SHA `4fcd1fd1fd142e4c21fd9738523b41e49cc034b760e3216ecc76e862efe0d4f2`；`PIDDirectSumHomotopy.lean` tree `c0191f530dba0a5bf6af194936d319ef8eec0c3c`，SHA `645971f74a8f38e07cfcb496cd28e1640ce4bf10510c59bede73bbc48e25c8bb`。无其他旧本地模块依赖。完整证明具体34.4，未声称一般34.2定理已补齐。仅本地验证冻结，不提交、不推送，不动受限或未固定范围。
