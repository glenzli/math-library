# 万有全纯函数与 Taylor 级数

给定一个整函数，只允许沿固定方向平移它的自变量，局部看到的函数值仍有可能逼近任意整函数。对单位圆盘内的全纯函数，只允许截取它的 Taylor 级数，也能在圆盘外的适当紧集上依次逼近任意目标。这两种万有性都来自一件可以逐次完成的事：写出一个多项式，使它在相互分开的两个观察区域满足各自的逼近条件。

## 正文

1. [沿固定方向平移，能看见多少整函数](01_universal_entire_translations.md)。用双端截断多项式同时控制原处和远处的读数，再通过 Baire 定理获得稠密的平移轨道。
2. [Taylor 部分和到了圆盘外还能做什么](02_universal_taylor_series.md)。用可数的圆盘外紧集族和 Mergelyan 定理构造万有 Taylor 级数，保留圆盘内原有的 Taylor 收敛。

[习题解答](SOLUTIONS.md)包含两种逼近的具体计算、完备性检验和反例。

## 先修与出处

需要一元复分析中的 Cauchy 积分公式、系数估计和 Taylor 展开。书系内见《复分析》第三章、定理 4.3 和命题 4.5。第一章给出所用的完备度量和 Baire 论证，第二章使用并精确陈述 Mergelyan 多项式逼近定理。[Mergelyan 原文](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=8302&wshow=paper)

整函数平移万有性源于 Birkhoff 1929 年的工作。单位圆盘上万有 Taylor 级数的稠密 $G_\delta$ 定理见 Nestoridis, *Universal Taylor series*, *Annales de l’Institut Fourier* 46 (1996), 1293–1306。两章对应 MSC2020 30K20 和 30K05。[平移背景](https://math.osu.edu/sites/math.osu.edu/files/Birkhoff.pdf) · [Taylor 原论文](https://aif.centre-mersenne.org/item/AIF_1996__46_5_1293_0/)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
