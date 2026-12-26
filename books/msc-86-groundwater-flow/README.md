# 地下水流动的数学

一块饱和砂层的两端水位不同，层内会建立怎样的水头场？夹进一层传水慢的介质之后，水头降主要发生在哪里？当含水层能够储水，边界给定以后还需要多久，水头才会接近稳态？

本册用 Darcy 定律和守恒回答这些问题。读者需掌握单变量和多变量微积分。第二章用到散度定理，第三章在水头扩散方程中使用初始条件、边界条件和简单的一阶常微分方程。全书采用 SI 单位，具体计算使用给定参数的理想模型。

## 正文

1. [水头、Darcy 通量与饱和守恒](01_hydraulic_head_and_darcy_flow.md)
2. [层状含水层的稳态边值问题](02_layered_aquifers_and_steady_boundaries.md)
3. [承压储水、瞬态扩散与径向水头](03_confined_storage_transients_and_radial_flow.md)

[习题解答](SOLUTIONS.md)

## 物理模型来源

阅读下面的分节可核对本册采用的物理量、经验定律和储水近似。所引版本为 William W. Woessner 和 Eileen P. Poeter 的 *Hydrogeologic Properties of Earth Materials and Principles of Groundwater Flow*，The Groundwater Project，2020 年出版，2024 年 12 月 21 日更新的线上版。 [版本说明](https://gw-project.org/books/hydrogeologic-properties-of-earth-materials-and-principles-of-groundwater-flow/)

- 第 1 章采用水头的压力项和高程项，以及饱和介质的线性 Darcy 通量定律。 [§4.2 水头](https://books.gw-project.org/hydrogeologic-properties-of-earth-materials-and-principles-of-groundwater-flow/chapter/hydraulic-head/) · [§4.5 Darcy 定律适用范围](https://books.gw-project.org/hydrogeologic-properties-of-earth-materials-and-principles-of-groundwater-flow/chapter/applicability-of-darcys-law/)
- 第 2 章分层等效传导率的边界数据与物理条件可参看原书的分层示例。两种方向的计算和唯一性证明在正文给出。 [Box 5 分层等效传导率](https://books.gw-project.org/hydrogeologic-properties-of-earth-materials-and-principles-of-groundwater-flow/chapter/equation-derivation-for-equivalent-k-and-a-4-layer-application/)
- 第 3 章采用承压比储水量和参考密度下的质量收支。正文从这些模型输入推导深度平均方程和有限环域解。 [§7.2 承压瞬态方程](https://books.gw-project.org/hydrogeologic-properties-of-earth-materials-and-principles-of-groundwater-flow/chapter/governing-equations-for-confined-transient-groundwater-flow/)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
