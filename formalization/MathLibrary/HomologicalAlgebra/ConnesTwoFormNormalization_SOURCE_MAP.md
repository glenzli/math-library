# Connes 升算子与外微分的归一化（练习24.2）

来源：[同调代数第24章练习24.2](../../../books/homological-algebra/24_hochschild_homology_and_connes_operator.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，76–80行，`ch24-ex02`，区间 SHA256 `e3b02661d835a849277fbd97853d15dce6583d40d5f322e48aca4c4a2feb014c`，固定整章 SHA256 `26e085548c12263eb672cf746ab1d4ba6f6d7b0b491f449ac332614985bc25ac`。独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 与当前前部增加2行，题面移至78–82，按标记提取逐字一致。

配对 [练习24.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十四章)，833–837行，`ch24-ex02-answer`，区间 SHA256 `6fc857a6034b755deb798081c5bbad24ccb03a703d7a6e57dd06eff313b28603`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。B公式19–24行 `c19f3f8009b15f1ec7d6ab3bfdfcc4da1dc58c77c4b52a6b60a94fd02b964a3b`，J公式44–52行 `53408159ff37e2a479b98f1f4f64499bc09bb58e6399264ceda0c0a0d1791e50`，三方精确匹配。原章其他审校差异不依赖。

[Lean 源码](ConnesTwoFormNormalization.lean) · [局部来源索引](ConnesTwoFormNormalization_SOURCE_INDEX.jsonl)

- 直接复用已冻结的 [NormalizedTwoFormCycle](NormalizedTwoFormCycle.lean)，tree `ab59cd75c6de0638030920fea161839009b78434`，Lean SHA256 `60de942be758489fb4c606a9498171634cd6835997c03cb8f79ec2d153fa781d`，与当前逐字一致，提供真实正规化链、Kähler 外幂、归一化 J2 与未归一化映射。
- `B1` 是实际正规化 C1→C2 的 k-线性映射：将首槽投到 Reduced，作两个内部槽的带符号轮换，再前插1。`B1_tmul/connes_yx` 核证真实公式和题面特例。
- `dRCoordinate/dR1` 用实际 Kähler 基坐标与标准偏导数构造外微分；`dR1_coordinates` 证明任意 p dx+q dy 的真实式 (∂x q−∂y p) dx∧dy，`dR_y_dx` 给 dy∧dx。
- `J2_first/second` 验证两项的实际 1/2 因子；`normalized_connes` 在正式 CharZero k 下得到同一个外微分，`unnormalized_connes` 得两倍，`exterior_derivative_ne_zero/normalization_is_necessary` 证真实结果不同。
- 完整具体题答，不冒认一般混合复形恒等式或 HKR 拟同构。19 个真实 Lean 声明、标准公理与精确来源核验；仅本地冻结，无提交推送。
