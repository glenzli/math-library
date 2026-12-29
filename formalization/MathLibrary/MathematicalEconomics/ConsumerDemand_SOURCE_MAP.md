# 两商品预算、需求与清算恒等式

教材来源：`books/mathematical-economics/`，修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。模块在 Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下核验。逐对象 Git 原文、题解、稳定锚和公理证据都在 `ConsumerDemand_SOURCE_INDEX.jsonl`；原题解不另计覆盖。

| 冻结对象 | Lean 声明 | 实际对应 |
| --- | --- | --- |
| 命题 1.1 | `linear_consumer_demand` | 收入可为零；严格占优、正比率并列和零比率并列的全部需求；真实达到最大效用。 |
| 命题 1.2 | `cobb_consumer_demand` | 任意严格正实指数、实际非负预算域；零收入的原点、正收入严格唯一、内点、预算及份额。 |
| 练习 1.1 | `linear_threshold_exercise` | 参数完整分支、临界线段、各分支角点、给定束最优 iff 临界参数。 |
| 练习 1.2 | `cobb_price_change_exercise` | 真实平方根效用最大值、两组唯一需求、支出份额及旧束在新报价下不可负担。 |
| 命题 2.2 | `two_goods_clearing` | 两条真实支出等式推出超额需求价值恒等式及两个市场清算等价，未假设最优。 |

`budget`、`budget_line`、`demand` 使用真实商品束和支出，非负域内没有外加市场供应上限。正指数 Cobb–Douglas 的唯一性用归一化坐标的对数切线不等式；这并未重证 Mathlib 的对数不等式，也未假定最优值、最优束或实幂性质作为额外输入。对两个具体练习均独立核对教材的配套答案。

这批不声称覆盖第二章的均衡存在唯一性、零价反例或任何福利定理。未改仓库共享入口，构建和 Math Workspace 对齐是在仅载入此模块和此锚稿的隔离工程完成。
