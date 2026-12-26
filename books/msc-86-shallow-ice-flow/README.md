# 浅冰流的数学

一条平坦床上的冰流线可以在中间堆积冰，并把这些冰输送到边缘。浅冰近似给出冰厚、表面坡度与通量之间的关系。沿流线累积质量收支后，稳态厚度便可用积分求出。两个例子的总积累量即使相同，中间各处要输送的冰量和最后得到的厚度也可以不同。

本册采用一维无量纲流线模型，研究无滑移下的 Glen 剪切通量、恒定积累的 Vialov 剖面以及非均匀积累和消融下的正厚度判据。读者需熟悉微积分、常微分方程与局部质量守恒。对应 MSC2020 的 86A40 冰川学。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=206)

## 正文

1. [Glen 剪切律与浅冰通量](01_glen_shear_and_shallow_ice_flux.md)
2. [恒定积累下的 Vialov 厚度剖面](02_vialov_profile_with_constant_accumulation.md)
3. [非均匀收支与正厚度条件](03_variable_mass_balance_and_positive_thickness.md)

[习题解答](SOLUTIONS.md)

## 来源

- Ed Bueler，*Stable finite volume element schemes for the shallow-ice approximation*。可对照第一章的无滑移浅冰通量和质量方程。 [论文](https://doi.org/10.1017/jog.2015.3)
- Anders Levermann 与 Ricarda Winkelmann，*A simple equation for the melt elevation feedback of ice sheets*，第 2.1 节。可对照第二章平坦床上的 Vialov 剖面。 [论文](https://doi.org/10.5194/tc-10-1799-2016)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
