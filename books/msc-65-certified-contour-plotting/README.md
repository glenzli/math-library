# 怎样给等值线作图附上误差保证

一张等值线图需要回答三个问题。采样点之间的曲线能偏离折线多远，落在同一矩形四边的交点各该和谁相连，拼好的线又能把真实曲线定位到什么范围。三个问题分别依靠导数界、双线性方程和整条曲线的横截条件。

全书使用一元微积分、矩形上的偏导数和有限图的基本术语。边长和误差都以所用坐标单位表示。推导采用实数精确运算，采样或计算有误差时用给定的区间表示。任意实值等值水平都可先从函数中减去，所以下文统一讨论零水平。

1. [两次采样之间，图线可能偏离多远](01_linear_interpolation_and_root_location.md) 给直线插值加上可靠的竖直围栏，并在有斜率下界时把函数值误差换成根的位置误差。
2. [方格四边都遇到等值线，该怎样配对](02_bilinear_contour_pairing.md) 用四个节点值决定双线性等值线的连接，保留恰好经过鞍点的交叉。
3. [把单元曲线拼起来，再定位真实曲线](03_grid_stitching_and_curve_location.md) 沿公共边拼接，建立误差带，并在一致的竖直导数下界下给出两条曲线的 Hausdorff 距离。

一元区间迭代与多项式根计数见《可靠数值计算》的[区间求根章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/verified-numerics/02_interval_root_enclosure.md)和[Bernstein 隔离章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/verified-numerics/16_bernstein_descartes_and_rational_root_isolation.md)。本书三章各有五道练习，推导见[习题解答](SOLUTIONS.md)。

## 自适应图与闭环续读

局部加密以后，公共边数据可能改变。可以先认证哪些粗细接缝不会接触零线，再用真实函数本身的环带条件检查闭环和面积。

4. [只细分一侧时，怎样保证图线不会断在边上](04_adaptive_meshes_and_safe_interfaces.md) 用边上同号和导数围栏决定哪些粗细边可以保留，再证明有限层补齐会结束。
5. [怎样确认一条闭合曲线，并给它的面积加围栏](05_certifying_closed_contours_and_area.md) 用真实函数的径向导数锁定闭环，再由有限半径读数给出面积区间。
