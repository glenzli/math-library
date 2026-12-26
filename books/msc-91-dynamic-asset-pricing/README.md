# 有限树上的动态资产定价

同一节点的持仓必须同时面对几个尚未知道的后继。对于某些终期支付，可以先在末期写下目标，再逐层反解持仓，把恰好足够的财富传到每一个节点。允许提前行权时，卖方还要用银行持仓保留当场支付和继续复制之间的差额。

本册以有限过滤树、一个银行账户和一个风险资产为模型，使用合成价格与支付。读者需掌握初等线性代数、有限概率和条件期望。《数理经济学》第十九至二十一章供查阅一期支付空间与静态超对冲，《最优停止》第一、三章供查阅 Snell 递推和 Doob 分解。本册从这些接口出发，给出多期自融资复制和卖方卖出后持续管理持仓的构造。主题对应 MSC2020 的 91G20，与 91G30 中的随机资产定价模型相邻。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=212)

## 正文

1. [有限信息树、自融资与二叉节点定价](01_filtration_self_financing_and_binary_nodes.md)
2. [多期复制、路径依赖与不完备节点](02_dynamic_replication_and_incomplete_nodes.md)
3. [美式票据、最优行权与卖方超复制](03_american_claims_and_seller_superhedging.md)

[习题解答](SOLUTIONS.md)

## 来源

- John C. Cox、Stephen A. Ross 与 Mark Rubinstein，*Option Pricing: A Simplified Approach*，*Journal of Financial Economics* 7(3)，1979，229–263 页。对应本册的二叉模型、向后递推及提前行权。 [原论文](https://doi.org/10.1016/0304-405X(79)90015-1)
- J. Michael Harrison 与 Stanley R. Pliska，*Martingales and Stochastic Integrals in the Theory of Continuous Trading*，*Stochastic Processes and their Applications* 11(3)，1981，215–260 页。对应自融资、贴现鞅与复制的框架。正文给出所用有限树结论的证明。 [原论文](https://doi.org/10.1016/0304-4149(81)90026-0)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
