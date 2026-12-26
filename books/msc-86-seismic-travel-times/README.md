# 层状介质中的地震波走时

一条射线穿过不同速度的层时，界面交点怎样选，才能让走时最短？快下层给出的头波何时比表面直达支先到？本书先把这两个问题写成带约束的走时最小化，再用连续分层的返回射线证明深度反演公式，说明使用走时数据时为什么需要辨认分支。

本书使用平面、各向同性和无量纲的合成层状模型。读者需要微积分、凸函数、换元积分与常微分方程基础。《数学声学》第 3 章的平面界面散射和《弹性与连续固体力学的数学基础》第 28 章的弹性表面波可作为相邻阅读。

## 正文

1. [穿过几层介质时，哪条路走时最短](01_layered_fermat_and_snell_slowness.md)。建立走时积分与 Snell 水平慢度，再证明它给出对任意穿层曲线的全局下界。
2. [快层中的头波何时可行，何时成为初至](02_two_layer_head_waves_and_first_arrivals.md)。优化触界路径，区分头波可行与成为初至的距离，推导由两条走时直线反求层厚的条件。
3. [返回射线的慢度怎样反推出转向深度](03_turning_rays_and_abel_depth_inversion.md)。推导连续介质的返回射线，用两次 Abel 积分恢复深度，并算出同一偏移的两个返回分支。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 两层的临界折射与走时几何。[UBC 地球物理课程，Ray Paths](https://www.eoas.ubc.ca/courses/eosc350/content/methods/meth_6/raypaths.html)
- Herglotz–Wiechert 反演及约化走时。[Nishida，地震波传播讲义](https://www.eri.u-tokyo.ac.jp/people/knishida/Lecture/Notes/Hadoron260325_Eng.pdf#page=208)
- 层状地震射线走时属于 86A15 的地震学主题。[MSC2020，第 206 页](https://msc2020.org/MSC_2020.pdf#page=206)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
