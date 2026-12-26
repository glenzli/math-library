# 表面辐射换热的数学

一束漫射辐射离开腔壁后，先到达另一处表面，再被吸收或反射。把第一次到达的比例记成矩阵，就能把几何关系、多次反射和净热流连接起来。面积互易是这三个步骤的共同约束，计算中即使每行仍然代表完整的比例，忽略面积互易也会使封闭系统失去总功率守恒。

本册研究透明介质中不透明灰漫表面的有限分区模型。读者需熟悉多重积分、矩阵和初等图论。第一章推导角系数，第二章证明吸收或外逸条件下有效辐射的唯一性，第三章计算两表面阻力与给定端点后的被动结点。对应 MSC2020 的 80A21 辐射换热。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=195)

## 正文

1. [Lambert 核与角系数](01_lambert_kernel_and_view_factors.md)
2. [有效辐射与多次反射](02_radiosity_and_multiple_reflections.md)
3. [净辐射热流与被动结点](03_net_radiative_flow_and_passive_nodes.md)

[习题解答](SOLUTIONS.md)

## 来源

- John H. Lienhard IV 与 John H. Lienhard V，*A Heat Transfer Textbook*，第六版，第十章。可对照漫反射表面的角系数、有效辐射及阻力计算。 [教材](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/6/1810/files/2024/04/AHTTv600.pdf#page=582)
- Idaho National Laboratory，*Heat Transfer Module* 的净辐射法部分。可对照面积平均后有效辐射、入射通量与被动表面的收支方程。 [方法说明](https://salamander.inl.gov/modules/heat_transfer/index.html)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
